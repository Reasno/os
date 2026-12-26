//! Finds IPP printers on the local network with multicast DNS (RFC 6762,
//! 6763). The query comes from an ordinary port, so printers answer it
//! directly and nothing else on the device needs to browse.

use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::io;
use std::net::{Ipv4Addr, SocketAddrV4, UdpSocket};
use std::time::{Duration, Instant};

const GROUP: Ipv4Addr = Ipv4Addr::new(224, 0, 0, 251);
const PORT: u16 = 5353;
const IPP: &str = "_ipp._tcp.local";
const IPPS: &str = "_ipps._tcp.local";
const TYPE_A: u16 = 1;
const TYPE_PTR: u16 = 12;
const TYPE_TXT: u16 = 16;
const TYPE_SRV: u16 = 33;

/// A printer that answered, with what it advertised.
#[derive(Clone, Debug, Default, PartialEq, Serialize)]
pub struct Found {
    /// The service's instance name, which is the printer's name for people.
    pub name: String,
    /// Its multicast DNS host name, such as `NPIC574FF.local`.
    pub host: String,
    pub address: Option<Ipv4Addr>,
    pub ipp_port: Option<u16>,
    pub ipps_port: Option<u16>,
    /// The IPP resource, such as `ipp/print`.
    pub resource: String,
    pub make_model: String,
    pub uuid: String,
    pub formats: Vec<String>,
    pub airprint: bool,
    pub everywhere: bool,
    pub color: bool,
    pub duplex: bool,
}

impl Found {
    /// Its addresses to try in turn: encrypted first, then by name before by number.
    pub fn uris(&self) -> Vec<String> {
        let mut uris = Vec::new();
        let mut hosts = vec![self.host.clone()];
        if let Some(address) = self.address {
            hosts.push(address.to_string());
        }
        for host in hosts.iter().filter(|h| !h.is_empty()) {
            for (scheme, port) in [("ipps", self.ipps_port), ("ipp", self.ipp_port)] {
                if let Some(port) = port {
                    uris.push(format!("{scheme}://{host}:{port}/{}", self.resource));
                }
            }
        }
        uris
    }

    /// Whether the printer at `uri` is this one: the same host and resource.
    pub fn matches(&self, uri: &str) -> bool {
        let Some((_, rest)) = uri.split_once("://") else { return false };
        let (authority, path) = rest.split_once('/').unwrap_or((rest, ""));
        let host = authority.rsplit_once(':').map_or(authority, |(host, _)| host).trim_end_matches('.');
        let same_host = host.eq_ignore_ascii_case(self.host.trim_end_matches('.')) || self.address.is_some_and(|a| host == a.to_string());
        same_host && path.trim_matches('/') == self.resource.trim_matches('/')
    }
}

/// A generic service instance discovered over mDNS.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ServiceInstance {
    /// Service type (lowercase), e.g. `_airplay._tcp.local`.
    pub service: String,
    /// Instance label (display name), e.g. `MiProjA1-45791`.
    pub name: String,
    /// Target host name without trailing dot, e.g. `MiProjA1.local`.
    pub host: String,
    pub address: Option<Ipv4Addr>,
    pub port: u16,
    /// Lowercased TXT key -> raw value.
    pub txt: BTreeMap<String, String>,
}

#[cfg(unix)]
fn is_tunnel_interface(name: &str) -> bool {
    name.starts_with("tun")
        || name.starts_with("tap")
        || name.starts_with("tailscale")
        || name.starts_with("utun")
        || name.starts_with("wg")
}

/// Returns whether an IPv4 interface address is eligible for LAN multicast
/// discovery. Preserves link-local (`169.254.0.0/16`) AutoIP links such as
/// directly connected Ethernet printers without DHCP.
fn is_eligible_multicast_ip(ip: Ipv4Addr) -> bool {
    !ip.is_loopback() && !ip.is_unspecified()
}

/// A physical IPv4 interface that can multicast, with its subnet mask used for
/// unicast discovery fallback.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct PhysicalInterface {
    pub ip: Ipv4Addr,
    pub netmask: Ipv4Addr,
}

/// The IPv4 addresses of physical interfaces that are up and can multicast,
/// excluding loopback and VPN/tunnel interfaces (`tun*`, `tap*`, `tailscale*`,
/// `utun*`, `wg*`) so LAN mDNS queries never route into a VPN tunnel.
#[cfg(unix)]
pub(crate) fn physical_interfaces() -> Vec<PhysicalInterface> {
    let mut found = Vec::new();
    let mut list: *mut libc::ifaddrs = std::ptr::null_mut();
    // SAFETY: getifaddrs fills a list that freeifaddrs releases; entries are read only in between.
    unsafe {
        if libc::getifaddrs(&mut list) != 0 {
            return found;
        }
        let mut entry = list;
        while !entry.is_null() {
            let e = &*entry;
            let flags = e.ifa_flags as libc::c_int;
            let wanted = libc::IFF_UP | libc::IFF_RUNNING | libc::IFF_MULTICAST;
            let skip_flags = libc::IFF_LOOPBACK | libc::IFF_POINTOPOINT;
            let is_tunnel = if !e.ifa_name.is_null() {
                let name = std::ffi::CStr::from_ptr(e.ifa_name).to_string_lossy();
                is_tunnel_interface(&name)
            } else {
                false
            };
            if flags & wanted == wanted
                && flags & skip_flags == 0
                && !is_tunnel
                && !e.ifa_addr.is_null()
                && (*e.ifa_addr).sa_family as libc::c_int == libc::AF_INET
            {
                let address = &*(e.ifa_addr as *const libc::sockaddr_in);
                let ip = Ipv4Addr::from(u32::from_be(address.sin_addr.s_addr));
                if is_eligible_multicast_ip(ip) {
                    let netmask = if !e.ifa_netmask.is_null()
                        && (*e.ifa_netmask).sa_family as libc::c_int == libc::AF_INET
                    {
                        let mask = &*(e.ifa_netmask as *const libc::sockaddr_in);
                        Ipv4Addr::from(u32::from_be(mask.sin_addr.s_addr))
                    } else {
                        Ipv4Addr::new(255, 255, 255, 0)
                    };
                    if !found.iter().any(|i: &PhysicalInterface| i.ip == ip) {
                        found.push(PhysicalInterface { ip, netmask });
                    }
                }
            }
            entry = e.ifa_next;
        }
        libc::freeifaddrs(list);
    }
    found
}

#[cfg(not(unix))]
pub(crate) fn physical_interfaces() -> Vec<PhysicalInterface> {
    Vec::new()
}

/// Upper bound of hosts probed by the unicast fallback on one interface.
/// Home LANs are /24 (254 hosts); larger subnets are capped so the scan stays
/// bounded and does not flood a network.
const MAX_UNICAST_HOSTS: usize = 1024;

/// Every usable host address in the interface's subnet (network+1 .. broadcast-1),
/// excluding the network and broadcast addresses, capped at
/// [`MAX_UNICAST_HOSTS`]. Returns an empty list for /31 and /32 links.
fn subnet_hosts(ip: Ipv4Addr, netmask: Ipv4Addr) -> Vec<Ipv4Addr> {
    let ip_u = u32::from(ip);
    let mask = u32::from(netmask);
    let network = ip_u & mask;
    let broadcast = network | !mask;
    let mut hosts = Vec::new();
    let mut current = network.saturating_add(1);
    while current < broadcast && hosts.len() < MAX_UNICAST_HOSTS {
        hosts.push(Ipv4Addr::from(current));
        current = current.saturating_add(1);
    }
    hosts
}

/// Sends the socket's multicast out of the interface with `address`.
#[cfg(unix)]
fn multicast_from(socket: &UdpSocket, address: &Ipv4Addr) -> std::io::Result<()> {
    use std::os::unix::io::AsRawFd;
    let value = libc::in_addr { s_addr: u32::from(*address).to_be() };
    // SAFETY: setsockopt reads an in_addr of the size given.
    let result = unsafe {
        libc::setsockopt(
            socket.as_raw_fd(),
            libc::IPPROTO_IP,
            libc::IP_MULTICAST_IF,
            &value as *const libc::in_addr as *const libc::c_void,
            std::mem::size_of::<libc::in_addr>() as libc::socklen_t,
        )
    };
    if result == 0 { Ok(()) } else { Err(std::io::Error::last_os_error()) }
}

#[cfg(not(unix))]
fn multicast_from(_socket: &UdpSocket, _address: &Ipv4Addr) -> std::io::Result<()> {
    Ok(())
}

const POLL_INTERVAL: Duration = Duration::from_millis(25);
const SENDS_PER_TICK: usize = 16;
const REPLIES_PER_TICK: usize = 64;

#[derive(Default)]
struct PendingQueries {
    multicast: VecDeque<Vec<u8>>,
    hosts: VecDeque<Ipv4Addr>,
}

#[derive(Default)]
struct SendStatus {
    sent_any: bool,
    last_error: Option<io::Error>,
}

impl SendStatus {
    /// A temporarily blocked datagram must stay at the front of its queue.
    fn dequeue(&mut self, result: io::Result<usize>) -> bool {
        match result {
            Ok(_) => self.sent_any = true,
            Err(e) if matches!(e.kind(), io::ErrorKind::WouldBlock | io::ErrorKind::Interrupted) => {
                self.last_error.get_or_insert(e);
                return false;
            }
            Err(e) => self.last_error = Some(e),
        }
        true
    }
}

impl PendingQueries {
    fn queue_multicast(&mut self, packet: &[u8]) {
        // A scheduled repeat may already be waiting for space on this socket.
        if !self.multicast.iter().any(|queued| queued == packet) {
            self.multicast.push_back(packet.to_vec());
        }
    }

    fn send_batch(&mut self, browse: &[u8], status: &mut SendStatus, mut send: impl FnMut(Ipv4Addr, &[u8]) -> io::Result<usize>) {
        let mut budget = SENDS_PER_TICK;
        while budget > 0 {
            let Some(packet) = self.multicast.front() else { break };
            budget -= 1;
            if !status.dequeue(send(GROUP, packet)) {
                break;
            }
            self.multicast.pop_front();
        }
        for _ in 0..budget {
            let Some(&host) = self.hosts.front() else { break };
            if !status.dequeue(send(host, browse)) {
                break;
            }
            self.hosts.pop_front();
        }
    }
}

/// Asks the local network for the given mDNS service types (e.g.
/// `["_airplay._tcp.local"]`) across every physical non-tunnel IPv4 interface
/// and returns all instances that answer within `wait`.
pub fn browse_services(service_types: &[&str], wait: Duration) -> Result<Vec<ServiceInstance>, String> {
    let mut bound = Vec::new();
    for iface in physical_interfaces() {
        if let Ok(sock) = UdpSocket::bind((iface.ip, 0)) {
            if sock.set_nonblocking(true).is_err() {
                continue;
            }
            let _ = sock.set_multicast_ttl_v4(255);
            let _ = multicast_from(&sock, &iface.ip);
            let hosts = subnet_hosts(iface.ip, iface.netmask).into();
            bound.push((sock, PendingQueries { hosts, ..Default::default() }));
        }
    }
    if bound.is_empty() {
        let sock = UdpSocket::bind((Ipv4Addr::UNSPECIFIED, 0)).map_err(|e| format!("cannot search the network: {e}"))?;
        sock.set_nonblocking(true).map_err(|e| format!("cannot search the network: {e}"))?;
        let _ = sock.set_multicast_ttl_v4(255);
        bound.push((sock, PendingQueries::default()));
    }
    browse_on(bound, service_types, wait, |socket, packet, dest| socket.send_to(packet, SocketAddrV4::new(dest, PORT)))
}

fn browse_on(
    mut bound: Vec<(UdpSocket, PendingQueries)>,
    service_types: &[&str],
    wait: Duration,
    mut send: impl FnMut(&UdpSocket, &[u8], Ipv4Addr) -> io::Result<usize>,
) -> Result<Vec<ServiceInstance>, String> {
    let services: Vec<(String, u16)> = service_types.iter().map(|s| ((*s).to_string(), TYPE_PTR)).collect();
    let browse = query(&services);
    let mut records = Records::for_services(service_types.iter().map(|s| s.to_lowercase()).collect());
    let mut status = SendStatus::default();
    let start = Instant::now();
    let mut buf = [0u8; 9000];
    let mut asked = 0;
    let mut followed = false;
    loop {
        // Drain replies before retrying sends, including replies from the last tick.
        for (socket, _) in &bound {
            for _ in 0..REPLIES_PER_TICK {
                let Ok((n, _)) = socket.recv_from(&mut buf) else { break };
                records.read(&buf[..n]);
            }
        }
        let elapsed = start.elapsed();
        if elapsed >= wait {
            break;
        }
        let mut ask = |packet: &[u8]| {
            for (_, pending) in &mut bound {
                pending.queue_multicast(packet);
            }
        };
        let next_ask = Duration::from_millis(400 * asked as u64 + 400 * (asked as u64 * asked as u64) / 2);
        if asked < 3 && elapsed >= next_ask {
            ask(&browse);
            asked += 1;
        } else if asked >= 3 && !followed && elapsed >= wait / 2 {
            followed = true;
            let missing = records.missing();
            for chunk in missing.chunks(8) {
                ask(&query(chunk));
            }
        }
        for (socket, pending) in &mut bound {
            pending.send_batch(&browse, &mut status, |dest, packet| send(socket, packet, dest));
        }
        std::thread::sleep(wait.saturating_sub(start.elapsed()).min(POLL_INTERVAL));
    }
    let found = records.instances_found();
    if found.is_empty() && !status.sent_any {
        if let Some(e) = status.last_error {
            return Err(format!("cannot search the network: {e}"));
        }
    }
    Ok(found)
}

/// Asks the network for IPP printers and returns those that answer within `wait`.
pub fn browse(wait: Duration) -> Result<Vec<Found>, String> {
    let raw = browse_services(&[IPP, IPPS], wait)?;
    Ok(printers_from_instances(raw))
}

fn printers_from_instances(instances: Vec<ServiceInstance>) -> Vec<Found> {
    let mut printers: Vec<Found> = Vec::new();
    for inst in instances {
        let secure = inst.service == IPPS;
        let uuid = inst.txt.get("uuid").cloned().unwrap_or_default().to_lowercase();
        let resource = inst.txt.get("rp").cloned().unwrap_or_else(|| "ipp/print".into());
        let same = |p: &Found| {
            if !uuid.is_empty() && !p.uuid.is_empty() {
                p.uuid == uuid
            } else {
                p.host.eq_ignore_ascii_case(&inst.host) && p.resource == resource
            }
        };
        let index = match printers.iter().position(same) {
            Some(index) => index,
            None => {
                let formats: Vec<String> = inst
                    .txt
                    .get("pdl")
                    .map(|p| p.split(',').map(|f| f.trim().to_lowercase()).filter(|f| !f.is_empty()).collect())
                    .unwrap_or_default();
                let flag = |key: &str| inst.txt.get(key).is_some_and(|v| v.eq_ignore_ascii_case("t"));
                let urf = inst.txt.get("urf").is_some_and(|v| !v.is_empty() && !v.eq_ignore_ascii_case("none"));
                printers.push(Found {
                    name: inst.name,
                    host: inst.host,
                    address: inst.address,
                    resource,
                    make_model: inst.txt.get("ty").cloned().unwrap_or_default(),
                    uuid,
                    airprint: urf || formats.iter().any(|f| f == "image/urf"),
                    everywhere: formats.iter().any(|f| f == "image/pwg-raster"),
                    formats,
                    color: flag("color"),
                    duplex: flag("duplex"),
                    ..Found::default()
                });
                printers.len() - 1
            }
        };
        let printer = &mut printers[index];
        if printer.address.is_none() {
            printer.address = inst.address;
        }
        if secure {
            printer.ipps_port = Some(inst.port);
        } else {
            printer.ipp_port = Some(inst.port);
        }
    }
    printers.sort_by_key(|p| p.name.to_lowercase());
    printers
}

fn query(questions: &[(String, u16)]) -> Vec<u8> {
    let mut out = vec![0, 0, 0, 0];
    out.extend_from_slice(&(questions.len() as u16).to_be_bytes());
    out.extend_from_slice(&[0, 0, 0, 0, 0, 0]);
    for (name, kind) in questions {
        for label in split_name(name) {
            out.push(label.len().min(63) as u8);
            out.extend_from_slice(&label.as_bytes()[..label.len().min(63)]);
        }
        out.push(0);
        out.extend_from_slice(&kind.to_be_bytes());
        // Class IN, with the unicast-response bit.
        out.extend_from_slice(&0x8001u16.to_be_bytes());
    }
    out
}

/// The labels of a name. An instance name may hold dots in its first label,
/// written `\.` here.
fn split_name(name: &str) -> Vec<String> {
    let mut labels = vec![String::new()];
    let mut chars = name.chars();
    while let Some(c) = chars.next() {
        match c {
            '\\' => labels.last_mut().unwrap().extend(chars.next()),
            '.' => labels.push(String::new()),
            c => labels.last_mut().unwrap().push(c),
        }
    }
    labels.retain(|l| !l.is_empty());
    labels
}

fn join_name(labels: &[String]) -> String {
    labels.iter().map(|l| l.replace('\\', "\\\\").replace('.', "\\.")).collect::<Vec<_>>().join(".")
}

struct Records {
    /// Service types accepted for PTR records (lowercase).
    wanted_services: BTreeSet<String>,
    /// Instance names under each service type.
    instances: BTreeMap<String, BTreeSet<String>>,
    /// Instance → (host, port).
    srv: HashMap<String, (String, u16)>,
    txt: HashMap<String, BTreeMap<String, String>>,
    a: HashMap<String, Ipv4Addr>,
    /// Lowercase name → the name as the device wrote it.
    names: HashMap<String, String>,
}

impl Default for Records {
    fn default() -> Self {
        Self::for_services([IPP.to_string(), IPPS.to_string()].into_iter().collect())
    }
}

impl Records {
    fn for_services(wanted_services: BTreeSet<String>) -> Self {
        Records {
            wanted_services,
            instances: BTreeMap::new(),
            srv: HashMap::new(),
            txt: HashMap::new(),
            a: HashMap::new(),
            names: HashMap::new(),
        }
    }

    fn key(&mut self, name: &str) -> String {
        let key = name.to_lowercase();
        self.names.entry(key.clone()).or_insert_with(|| name.to_string());
        key
    }

    fn read(&mut self, packet: &[u8]) {
        let Some(records) = parse(packet) else { return };
        for record in records {
            let owner = self.key(&record.name);
            match record.data {
                Data::Ptr(target) if self.wanted_services.contains(&owner) => {
                    let target = self.key(&target);
                    self.instances.entry(owner).or_default().insert(target);
                }
                Data::Srv(host, port) => {
                    self.srv.insert(owner, (host.trim_end_matches('.').to_string(), port));
                }
                Data::Txt(entries) => {
                    self.txt.insert(owner, entries);
                }
                Data::A(address) => {
                    self.a.insert(owner, address);
                }
                Data::Ptr(_) => {}
            }
        }
    }

    /// The questions to ask for instances and hosts still without records.
    fn missing(&self) -> Vec<(String, u16)> {
        let mut questions = Vec::new();
        for instance in self.instances.values().flatten() {
            let name = self.names.get(instance).cloned().unwrap_or_else(|| instance.clone());
            if !self.srv.contains_key(instance) {
                questions.push((name.clone(), TYPE_SRV));
            }
            if !self.txt.contains_key(instance) {
                questions.push((name, TYPE_TXT));
            }
        }
        for (host, _) in self.srv.values() {
            if !self.a.contains_key(&host.to_lowercase()) {
                questions.push((host.clone(), TYPE_A));
            }
        }
        questions.sort();
        questions.dedup();
        questions
    }

    fn instances_found(&self) -> Vec<ServiceInstance> {
        let mut out = Vec::new();
        for (service, instances) in &self.instances {
            for instance in instances {
                let Some((host, port)) = self.srv.get(instance) else { continue };
                let txt = self.txt.get(instance).cloned().unwrap_or_default();
                let label = self.names.get(instance).map(|n| split_name(n)).and_then(|l| l.into_iter().next()).unwrap_or_default();
                out.push(ServiceInstance {
                    service: service.clone(),
                    name: label,
                    host: host.clone(),
                    address: self.a.get(&host.to_lowercase()).copied(),
                    port: *port,
                    txt,
                });
            }
        }
        out
    }

    #[cfg(test)]
    fn found(&self) -> Vec<Found> {
        printers_from_instances(self.instances_found())
    }
}

struct Record {
    name: String,
    data: Data,
}

enum Data {
    Ptr(String),
    Srv(String, u16),
    Txt(BTreeMap<String, String>),
    A(Ipv4Addr),
}

/// The answer, authority and additional records of a response.
fn parse(packet: &[u8]) -> Option<Vec<Record>> {
    let u16_at = |at: usize| packet.get(at..at + 2).map(|b| u16::from_be_bytes([b[0], b[1]]));
    let flags = u16_at(2)?;
    if flags & 0x8000 == 0 {
        return None;
    }
    let questions = u16_at(4)?;
    let records = u16_at(6)? as usize + u16_at(8)? as usize + u16_at(10)? as usize;
    let mut at = 12;
    for _ in 0..questions {
        at = read_name(packet, at)?.1 + 4;
    }
    let mut out = Vec::new();
    for _ in 0..records {
        let (labels, next) = read_name(packet, at)?;
        let kind = u16_at(next)?;
        let length = u16_at(next + 8)? as usize;
        let start = next + 10;
        let rdata = packet.get(start..start + length)?;
        at = start + length;
        let data = match kind {
            TYPE_PTR => Data::Ptr(join_name(&read_name(packet, start)?.0)),
            TYPE_SRV if length >= 7 => {
                let port = u16::from_be_bytes([rdata[4], rdata[5]]);
                Data::Srv(read_name(packet, start + 6)?.0.join("."), port)
            }
            TYPE_TXT => {
                let mut entries = BTreeMap::new();
                let mut i = 0;
                while i < rdata.len() {
                    let n = rdata[i] as usize;
                    let Some(entry) = rdata.get(i + 1..i + 1 + n) else { break };
                    let entry = String::from_utf8_lossy(entry);
                    let (key, value) = entry.split_once('=').unwrap_or((&entry, ""));
                    // The first occurrence of a key counts (RFC 6763, 6.4).
                    entries.entry(key.to_lowercase()).or_insert_with(|| value.to_string());
                    i += 1 + n;
                }
                Data::Txt(entries)
            }
            TYPE_A if length == 4 => Data::A(Ipv4Addr::new(rdata[0], rdata[1], rdata[2], rdata[3])),
            _ => continue,
        };
        out.push(Record { name: join_name(&labels), data });
    }
    Some(out)
}

/// The labels of the name at `at`, following compression pointers, and where the name ends.
fn read_name(packet: &[u8], mut at: usize) -> Option<(Vec<String>, usize)> {
    let mut labels = Vec::new();
    let mut end = None;
    for _ in 0..128 {
        let length = *packet.get(at)? as usize;
        if length == 0 {
            return Some((labels, end.unwrap_or(at + 1)));
        }
        if length & 0xC0 == 0xC0 {
            let pointer = ((length & 0x3F) << 8) | *packet.get(at + 1)? as usize;
            end.get_or_insert(at + 2);
            at = pointer;
            continue;
        }
        labels.push(String::from_utf8_lossy(packet.get(at + 1..at + 1 + length)?).into_owned());
        at += 1 + length;
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    fn name(out: &mut Vec<u8>, labels: &[&str]) {
        for label in labels {
            out.push(label.len() as u8);
            out.extend_from_slice(label.as_bytes());
        }
        out.push(0);
    }

    fn record(out: &mut Vec<u8>, owner: &[u8], kind: u16, rdata: &[u8]) {
        out.extend_from_slice(owner);
        out.extend_from_slice(&kind.to_be_bytes());
        out.extend_from_slice(&0x8001u16.to_be_bytes());
        out.extend_from_slice(&120u32.to_be_bytes());
        out.extend_from_slice(&(rdata.len() as u16).to_be_bytes());
        out.extend_from_slice(rdata);
    }

    /// An answer like the HP M277dw's: PTR, then SRV, TXT and A in the additional section.
    fn answer(service: &str, port: u16) -> Vec<u8> {
        let mut packet = vec![0, 0, 0x84, 0, 0, 0, 0, 1, 0, 0, 0, 3];
        let mut owner = Vec::new();
        name(&mut owner, &[service, "_tcp", "local"]);
        let mut instance = Vec::new();
        name(&mut instance, &["HP Color LaserJet MFP M277dw", service, "_tcp", "local"]);
        record(&mut packet, &owner, TYPE_PTR, &instance);
        let mut srv = vec![0, 0, 0, 0];
        srv.extend_from_slice(&port.to_be_bytes());
        let mut host = Vec::new();
        name(&mut host, &["NPIC574FF", "local"]);
        srv.extend_from_slice(&host);
        // The instance name again, compressed to point at the PTR record's rdata.
        let instance_at = 12 + owner.len() + 10;
        let pointer = [0xC0 | (instance_at >> 8) as u8, instance_at as u8];
        record(&mut packet, &pointer, TYPE_SRV, &srv);
        let mut txt = Vec::new();
        for entry in ["txtvers=1", "rp=ipp/print", "ty=HP Color LaserJet MFP M277dw", "pdl=image/urf,application/pdf,image/jpeg",
                      "URF=V1.4,CP99,W8,SRGB24,DM1,RS600", "Color=T", "Duplex=T", "UUID=564E4238-4842-5243-4E32-B05ADAC574FF"] {
            txt.push(entry.len() as u8);
            txt.extend_from_slice(entry.as_bytes());
        }
        record(&mut packet, &pointer, TYPE_TXT, &txt);
        record(&mut packet, &host, TYPE_A, &[192, 168, 1, 23]);
        packet
    }

    #[test]
    fn an_airprint_printer_answering_both_services_is_found_once() {
        let mut records = Records::default();
        records.read(&answer("_ipp", 631));
        records.read(&answer("_ipps", 631));
        assert!(records.missing().is_empty());
        let found = records.found();
        assert_eq!(found.len(), 1);
        let printer = &found[0];
        assert_eq!(printer.name, "HP Color LaserJet MFP M277dw");
        assert_eq!(printer.host, "NPIC574FF.local");
        assert_eq!(printer.address, Some(Ipv4Addr::new(192, 168, 1, 23)));
        assert_eq!((printer.ipp_port, printer.ipps_port), (Some(631), Some(631)));
        assert!(printer.airprint && !printer.everywhere && printer.color && printer.duplex);
        assert_eq!(printer.uuid, "564e4238-4842-5243-4e32-b05adac574ff");
        assert_eq!(
            printer.uris(),
            [
                "ipps://NPIC574FF.local:631/ipp/print",
                "ipp://NPIC574FF.local:631/ipp/print",
                "ipps://192.168.1.23:631/ipp/print",
                "ipp://192.168.1.23:631/ipp/print"
            ]
        );
        assert!(printer.matches("ipps://npic574ff.local.:631/ipp/print"));
        assert!(printer.matches("ipp://192.168.1.23/ipp/print"));
        assert!(!printer.matches("ipp://NPIC574FF.local/ipp/faxout"));
    }

    #[test]
    fn a_printer_without_its_records_is_asked_again() {
        let mut packet = answer("_ipp", 631);
        // Keep only the PTR answer.
        packet[11] = 0;
        let mut records = Records::default();
        records.read(&packet);
        assert!(records.found().is_empty());
        let missing = records.missing();
        assert_eq!(missing.len(), 2);
        assert!(missing.iter().all(|(name, _)| name == "HP Color LaserJet MFP M277dw._ipp._tcp.local"));
        let query = query(&missing);
        assert_eq!(&query[4..6], &[0, 2]);
    }

    #[test]
    fn names_with_dots_keep_their_labels() {
        let name = join_name(&["Office v2.1".into(), "_ipp".into(), "_tcp".into(), "local".into()]);
        assert_eq!(name, "Office v2\\.1._ipp._tcp.local");
        assert_eq!(split_name(&name), ["Office v2.1", "_ipp", "_tcp", "local"]);
    }

    #[test]
    fn multicast_interface_filter_keeps_link_local_and_skips_loopback_and_tunnels() {
        assert!(is_eligible_multicast_ip(Ipv4Addr::new(169, 254, 12, 34)));
        assert!(is_eligible_multicast_ip(Ipv4Addr::new(192, 168, 1, 50)));
        assert!(!is_eligible_multicast_ip(Ipv4Addr::LOCALHOST));
        assert!(!is_eligible_multicast_ip(Ipv4Addr::UNSPECIFIED));
        #[cfg(unix)]
        {
            assert!(is_tunnel_interface("tun0"));
            assert!(is_tunnel_interface("tun-usb0"));
            assert!(is_tunnel_interface("tailscale0"));
            assert!(is_tunnel_interface("wg0"));
            assert!(is_tunnel_interface("utun4"));
            assert!(!is_tunnel_interface("eth0"));
            assert!(!is_tunnel_interface("wlan0"));
        }
    }

    #[test]
    fn subnet_hosts_covers_a_full_24_without_network_or_broadcast() {
        let hosts = subnet_hosts(Ipv4Addr::new(192, 168, 31, 158), Ipv4Addr::new(255, 255, 255, 0));
        assert_eq!(hosts.len(), 254);
        assert_eq!(hosts.first().unwrap(), &Ipv4Addr::new(192, 168, 31, 1));
        assert_eq!(hosts.last().unwrap(), &Ipv4Addr::new(192, 168, 31, 254));
        assert!(!hosts.contains(&Ipv4Addr::new(192, 168, 31, 0)));
        assert!(!hosts.contains(&Ipv4Addr::new(192, 168, 31, 255)));
        // The interface's own address is probed too; it simply does not answer itself.
        assert!(hosts.contains(&Ipv4Addr::new(192, 168, 31, 158)));
    }

    #[test]
    fn subnet_hosts_is_empty_for_point_to_point_and_host_routes() {
        assert!(subnet_hosts(Ipv4Addr::new(10, 0, 0, 1), Ipv4Addr::new(255, 255, 255, 255)).is_empty());
        // /31 has only network and broadcast, so there is no host to probe.
        assert!(subnet_hosts(Ipv4Addr::new(10, 0, 0, 0), Ipv4Addr::new(255, 255, 255, 254)).is_empty());
    }

    #[test]
    fn subnet_hosts_caps_large_subnets() {
        let hosts = subnet_hosts(Ipv4Addr::new(10, 1, 2, 3), Ipv4Addr::new(0, 0, 0, 0));
        assert_eq!(hosts.len(), MAX_UNICAST_HOSTS);
        assert_eq!(hosts.first().unwrap(), &Ipv4Addr::new(0, 0, 0, 1));
    }

    #[test]
    fn blocked_multicast_does_not_hide_replies_or_skip_a_blocked_unicast_host() {
        let socket = UdpSocket::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
        socket.set_nonblocking(true).unwrap();
        let responder = UdpSocket::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
        let first = Ipv4Addr::new(192, 0, 2, 1);
        let second = Ipv4Addr::new(192, 0, 2, 2);
        let pending = PendingQueries { hosts: [first, second].into(), ..Default::default() };
        let mut attempts = Vec::new();
        let mut blocked_once = false;
        let found = browse_on(vec![(socket, pending)], &[IPP, IPPS], Duration::from_millis(250), |sock, packet, dest| {
            if dest == GROUP {
                return Err(io::ErrorKind::WouldBlock.into());
            }
            attempts.push(dest);
            if dest == second && !blocked_once {
                blocked_once = true;
                return Err(io::ErrorKind::WouldBlock.into());
            }
            let reply = if dest == first { answer("_ipp", 631) } else { answer("_ipps", 443) };
            responder.send_to(&reply, sock.local_addr()?)?;
            Ok(packet.len())
        }).unwrap();
        assert_eq!(attempts, [first, second, second]);
        assert_eq!(found.iter().map(|d| (d.service.as_str(), d.port)).collect::<Vec<_>>(), [(IPP, 631), (IPPS, 443)]);
    }

    #[test]
    fn large_subnet_yields_between_batches_and_new_multicast_goes_first() {
        let hosts = subnet_hosts(Ipv4Addr::new(192, 0, 2, 1), Ipv4Addr::new(255, 255, 255, 0));
        let mut pending = PendingQueries { hosts: hosts.clone().into(), ..Default::default() };
        let mut status = SendStatus::default();
        let mut visits = Vec::new();
        pending.send_batch(&[], &mut status, |dest, _| { visits.push(dest); Ok(1) });
        assert_eq!(visits, hosts[..SENDS_PER_TICK]);
        pending.queue_multicast(&[1]);
        visits.clear();
        pending.send_batch(&[], &mut status, |dest, _| { visits.push(dest); Ok(1) });
        assert_eq!(visits[0], GROUP);
        assert_eq!(visits[1..], hosts[SENDS_PER_TICK..2 * SENDS_PER_TICK - 1]);
    }

    #[test]
    fn reports_a_permanent_error_if_no_query_could_be_sent() {
        let socket = UdpSocket::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
        socket.set_nonblocking(true).unwrap();
        let err = browse_on(vec![(socket, PendingQueries::default())], &[IPP], POLL_INTERVAL, |_, _, _| {
            Err(io::Error::new(io::ErrorKind::NetworkUnreachable, "no route"))
        }).unwrap_err();
        assert!(err.contains("no route"), "{err}");
    }
}
