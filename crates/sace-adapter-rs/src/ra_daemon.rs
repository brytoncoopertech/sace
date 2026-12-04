//! Warm persistent `rust-analyzer` daemon: one LSP child per crate mirror, kept alive across
//! `validate_scoped` calls so its in-memory Salsa database answers incremental diagnostics in
//! milliseconds.
//!
//! Invariants (named after the SACE model):
//! - `invNoStaleDiagnostics`: every URI has a monotonically increasing `doc_version`; overlays are
//!   synchronised with `didOpen`/`didChange` (synchronous in RA) BEFORE any pull, and pull
//!   responses are matched by request id — responses to abandoned requests are dropped. Pushed
//!   `publishDiagnostics` are only ever current when they carry exactly the last version sent.
//! - `invOverlayMatchesSnapshot`: RA's view of every projected file equals the projection. Files
//!   that leave the overlay are reverted with a full-text `didChange` to their on-disk base (RA
//!   reloads closed files from disk *asynchronously*, so `didClose` is never used to revert content
//!   that differs from disk); a vanished file that exists only in memory forces a daemon restart.
//! - `invMemoryAndProcessBounded`: at most `SACE_RS_RA_MAX_VFS_OVERLAYS` open documents
//!   (default [`MAX_VFS_OVERLAYS`]; least-recently-used base-equal documents are closed first), a
//!   request budget and an RSS budget; `Drop` always kills and reaps the child.
//! - `invFailClosedOnDaemonFault`: any crash, timeout, protocol error or unhealthy status is
//!   returned as an error so the caller escalates to direct `rustc`; this module never approves.

use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, Stdio};
use std::sync::mpsc::{Receiver, RecvTimeoutError, channel};
use std::time::{Duration, Instant};

/// Default cap on open overlay documents (`SACE_RS_RA_MAX_VFS_OVERLAYS` overrides it).
pub(crate) const MAX_VFS_OVERLAYS: usize = 256;

const MAX_FRAME_BYTES: usize = 64 << 20;
const RSS_SAMPLE_EVERY: u64 = 16;
const MAX_RETRIES: u32 = 5;

// ── LSP base protocol framing ───────────────────────────────────────────────────────────────

pub(crate) fn encode_frame(msg: &Value) -> Vec<u8> {
    let body = msg.to_string();
    let mut out = format!("Content-Length: {}\r\n\r\n", body.len()).into_bytes();
    out.extend_from_slice(body.as_bytes());
    out
}

fn invalid(msg: impl Into<String>) -> std::io::Error {
    std::io::Error::new(std::io::ErrorKind::InvalidData, msg.into())
}

/// Read one `Content-Length`-framed message. `Ok(None)` on a clean EOF between messages.
pub(crate) fn read_frame<R: BufRead>(r: &mut R) -> std::io::Result<Option<Vec<u8>>> {
    let mut len: Option<usize> = None;
    let mut saw_header = false;
    loop {
        let mut line = String::new();
        if r.read_line(&mut line)? == 0 {
            return if saw_header {
                Err(std::io::Error::new(
                    std::io::ErrorKind::UnexpectedEof,
                    "EOF inside an LSP header",
                ))
            } else {
                Ok(None)
            };
        }
        saw_header = true;
        let t = line.trim_end_matches(['\r', '\n']);
        if t.is_empty() {
            break;
        }
        if let Some((k, v)) = t.split_once(':')
            && k.trim().eq_ignore_ascii_case("content-length")
        {
            len = Some(
                v.trim()
                    .parse()
                    .map_err(|e| invalid(format!("bad Content-Length `{}`: {e}", v.trim())))?,
            );
        }
    }
    let len = len.ok_or_else(|| invalid("LSP header without Content-Length"))?;
    if len > MAX_FRAME_BYTES {
        return Err(invalid(format!("LSP frame of {len} bytes exceeds the cap")));
    }
    let mut buf = vec![0; len];
    r.read_exact(&mut buf)?;
    Ok(Some(buf))
}

/// RFC 8089 `file:` URI of `p`, percent-encoded. On Windows a drive path becomes
/// `file:///C:/...` and a UNC path `file://server/share/...`, after any verbatim `\\?\` prefix
/// is dropped, because rust-analyzer matches documents by these exact URIs.
pub(crate) fn path_to_uri(p: &Path) -> String {
    path_text_to_uri(&p.to_string_lossy(), cfg!(windows))
}

/// [`path_to_uri`] over the path's text; `windows` selects Windows path syntax.
fn path_text_to_uri(text: &str, windows: bool) -> String {
    let mut out = String::from("file://");
    let mut path = text.to_string();
    let mut drive = false;
    if windows {
        let plain = match text.strip_prefix(r"\\?\") {
            Some(rest) => rest
                .strip_prefix(r"UNC\")
                .map_or_else(|| rest.to_string(), |unc| format!(r"\\{unc}")),
            None => text.to_string(),
        };
        path = plain.replace('\\', "/");
        if let Some(unc) = path.strip_prefix("//") {
            // The UNC server is the URI authority: `file://server/share/...`.
            path = unc.to_string();
        } else {
            let b = path.as_bytes();
            drive = b.len() >= 2 && b[0].is_ascii_alphabetic() && b[1] == b':';
            if drive {
                path.insert(0, '/');
            }
        }
    }
    for (i, b) in path.bytes().enumerate() {
        match b {
            b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'-' | b'.' | b'_' | b'~' | b'/' => {
                out.push(char::from(b));
            }
            // The drive colon of `/C:/...` stays literal.
            b':' if drive && i == 2 => out.push(':'),
            _ => _ = write!(out, "%{b:02X}"),
        }
    }
    out
}

// ── Version monotonicity ────────────────────────────────────────────────────────────────────

/// Per-URI `doc_version`, monotonically increasing for the daemon's lifetime (it survives
/// `didClose`, so a reopened document never reuses a version).
#[derive(Debug, Default)]
pub(crate) struct VersionGate {
    current: BTreeMap<String, i32>,
}

impl VersionGate {
    pub(crate) fn next(&mut self, key: &str) -> i32 {
        let v = self.current.entry(key.to_string()).or_insert(0);
        *v += 1;
        *v
    }

    pub(crate) fn current(&self, key: &str) -> Option<i32> {
        self.current.get(key).copied()
    }

    /// A pushed diagnostic set is only current if it carries exactly the last version sent.
    /// Older (stale), newer (impossible) and unversioned sets are all discarded.
    pub(crate) fn accepts(&self, key: &str, version: Option<i64>) -> bool {
        matches!((self.current(key), version), (Some(c), Some(v)) if i64::from(c) == v)
    }
}

// ── VFS overlay planner ─────────────────────────────────────────────────────────────────────

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum VfsAction {
    Open {
        rel: String,
        version: i32,
        text: String,
    },
    Change {
        rel: String,
        version: i32,
        text: String,
    },
    Close {
        rel: String,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum PlanError {
    /// An in-memory-only document must disappear; RA removes such files asynchronously, so the
    /// only stale-free option is a fresh daemon.
    Restart(String),
    /// More files differ from disk than the overlay cap allows.
    OverCap(usize),
}

#[derive(Debug)]
struct OpenDoc {
    text: String,
    base_equal: bool,
    last_used: u64,
}

#[derive(Debug)]
pub(crate) struct OverlayVfs {
    docs: BTreeMap<String, OpenDoc>,
    pub gate: VersionGate,
    tick: u64,
    cap: usize,
}

impl OverlayVfs {
    pub(crate) fn new(cap: usize) -> Self {
        Self {
            docs: BTreeMap::new(),
            gate: VersionGate::default(),
            tick: 0,
            cap,
        }
    }

    pub(crate) fn open_count(&self) -> usize {
        self.docs.len()
    }

    /// Plan the notifications that make RA's view equal `want` over the on-disk base.
    /// `want` holds every projected file whose content differs from disk (or is not on disk);
    /// `base` reads a file's on-disk content. Validation happens before any state changes, so an
    /// `Err` leaves the planner exactly in sync with RA.
    pub(crate) fn plan(
        &mut self,
        want: &BTreeMap<String, String>,
        base: &mut dyn FnMut(&str) -> Option<String>,
    ) -> Result<Vec<VfsAction>, PlanError> {
        if want.len() > self.cap {
            return Err(PlanError::OverCap(want.len()));
        }
        let mut reverts: Vec<(String, Option<String>)> = Vec::new();
        for rel in self.docs.keys().filter(|r| !want.contains_key(*r)) {
            match base(rel) {
                Some(b) => reverts.push((rel.clone(), Some(b))),
                None => {
                    return Err(PlanError::Restart(format!(
                        "in-memory document `{rel}` left the overlay"
                    )));
                }
            }
        }
        self.tick += 1;
        let tick = self.tick;
        let mut actions = Vec::new();
        for (rel, text) in want {
            match self.docs.get_mut(rel) {
                Some(doc) if doc.text == *text => {
                    doc.base_equal = false;
                    doc.last_used = tick;
                }
                Some(doc) => {
                    doc.text.clone_from(text);
                    doc.base_equal = false;
                    doc.last_used = tick;
                    actions.push(VfsAction::Change {
                        rel: rel.clone(),
                        version: self.gate.next(rel),
                        text: text.clone(),
                    });
                }
                None => {
                    self.docs.insert(
                        rel.clone(),
                        OpenDoc {
                            text: text.clone(),
                            base_equal: false,
                            last_used: tick,
                        },
                    );
                    actions.push(VfsAction::Open {
                        rel: rel.clone(),
                        version: self.gate.next(rel),
                        text: text.clone(),
                    });
                }
            }
        }
        for (rel, b) in reverts {
            let Some(b) = b else { continue };
            let Some(doc) = self.docs.get_mut(&rel) else {
                continue;
            };
            if doc.text != b {
                doc.text.clone_from(&b);
                doc.last_used = tick;
                actions.push(VfsAction::Change {
                    rel: rel.clone(),
                    version: self.gate.next(&rel),
                    text: b,
                });
            }
            doc.base_equal = true;
        }
        while self.docs.len() > self.cap {
            let Some(victim) = self
                .docs
                .iter()
                .filter(|(_, d)| d.base_equal)
                .min_by_key(|(_, d)| d.last_used)
                .map(|(r, _)| r.clone())
            else {
                break;
            };
            // Closing a document whose text equals disk is content-neutral even though RA
            // reloads it asynchronously.
            self.docs.remove(&victim);
            actions.push(VfsAction::Close { rel: victim });
        }
        Ok(actions)
    }
}

// ── Configuration ──────────────────────────────────────────────────────────────────────────

/// Budgets of the warm daemon, read from the environment once per call ([`RaConfig::from_env`]).
/// Unset, empty or unparsable values fall back to the default.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct RaConfig {
    /// `SACE_RS_RA_INIT_TIMEOUT_MS` (default 15000): workspace load plus the first pull.
    pub init_timeout: Duration,
    /// `SACE_RS_RA_TIMEOUT_MS` (default 5000): each warm diagnostics round.
    pub timeout: Duration,
    /// `SACE_RS_RA_MAX_REQUESTS` (default 500): LSP requests before the daemon is recycled.
    pub max_requests: u64,
    /// `SACE_RS_RA_MAX_RSS_MIB` (default 1024 MiB), stored in KiB: RSS before recycling.
    pub max_rss_kib: u64,
    /// `SACE_RS_RA_MAX_VFS_OVERLAYS` (default [`MAX_VFS_OVERLAYS`], at least 1): open overlay
    /// documents. A call whose projection differs from disk in more files is `Unsuitable` and
    /// escalates to rustc. Fixed for a daemon's lifetime (read when it is spawned).
    pub max_vfs_overlays: usize,
}

impl RaConfig {
    pub(crate) fn from_env() -> Self {
        Self::from_lookup(|var| std::env::var(var).ok())
    }

    /// [`RaConfig::from_env`] over an arbitrary variable lookup (tests never mutate the process
    /// environment).
    pub(crate) fn from_lookup(get: impl Fn(&str) -> Option<String>) -> Self {
        let num = |var: &str, default: u64| {
            get(var)
                .and_then(|v| v.trim().parse::<u64>().ok())
                .unwrap_or(default)
        };
        let overlays = num("SACE_RS_RA_MAX_VFS_OVERLAYS", MAX_VFS_OVERLAYS as u64).max(1);
        Self {
            init_timeout: Duration::from_millis(num("SACE_RS_RA_INIT_TIMEOUT_MS", 15_000)),
            timeout: Duration::from_millis(num("SACE_RS_RA_TIMEOUT_MS", 5_000)),
            max_requests: num("SACE_RS_RA_MAX_REQUESTS", 500),
            max_rss_kib: num("SACE_RS_RA_MAX_RSS_MIB", 1024).saturating_mul(1024),
            max_vfs_overlays: usize::try_from(overlays).unwrap_or(usize::MAX),
        }
    }
}

/// `SACE_RUST_ANALYZER`, else the `rust-analyzer` of the same toolchain as `cargo`, else
/// `rustup which rust-analyzer` (run in the original manifest dir so its toolchain pin applies),
/// else `rust-analyzer` on `PATH`.
pub(crate) fn locate_rust_analyzer(cargo: &str, manifest_dir: &Path) -> PathBuf {
    if let Ok(p) = std::env::var("SACE_RUST_ANALYZER") {
        return PathBuf::from(p);
    }
    let exe = format!("rust-analyzer{}", std::env::consts::EXE_SUFFIX);
    let cargo = Path::new(cargo);
    if cargo.is_absolute()
        && let Some(sibling) = cargo.parent().map(|d| d.join(&exe))
        && sibling.is_file()
    {
        return sibling;
    }
    if let Ok(out) = sace_host::command("rustup")
        .args(["which", "rust-analyzer"])
        .current_dir(manifest_dir)
        .stdin(Stdio::null())
        .stderr(Stdio::null())
        .output()
        && out.status.success()
    {
        let p = PathBuf::from(String::from_utf8_lossy(&out.stdout).trim());
        if p.is_file() {
            return p;
        }
    }
    PathBuf::from(exe)
}

pub(crate) fn init_options(target_dir: &Path, all_targets: bool) -> Value {
    json!({
        "checkOnSave": false,
        "cachePriming": { "enable": true },
        "diagnostics": { "enable": true, "experimental": { "enable": true } },
        "files": { "watcher": "client" },
        "cfg": { "setTest": all_targets },
        "cargo": {
            "targetDir": target_dir.to_string_lossy(),
            "buildScripts": { "enable": true },
        },
        "procMacro": { "enable": true },
    })
}

// ── Daemon ─────────────────────────────────────────────────────────────────────────────────

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum RaError {
    /// Still loading / priming: escalate this call, keep the daemon warming.
    NotReady(String),
    /// This edit cannot be represented within the budget: escalate, keep the daemon.
    Unsuitable(String),
    /// Crash, timeout, protocol error, unhealthy: kill the daemon and escalate.
    Fault(String),
}

impl RaError {
    pub(crate) fn describe(&self) -> String {
        match self {
            RaError::NotReady(m) => format!("not ready: {m}"),
            RaError::Unsuitable(m) => format!("unsuitable: {m}"),
            RaError::Fault(m) => format!("fault: {m}"),
        }
    }
}

enum Inbound {
    Msg(Value),
    Closed(String),
}

enum Pumped {
    Response(Value),
    Other,
    Timeout,
}

fn now() -> Instant {
    crate::check::monotonic_now()
}

#[derive(Debug)]
pub(crate) struct RaDaemon {
    child: Child,
    stdin: ChildStdin,
    rx: Receiver<Inbound>,
    pid: u32,
    root: PathBuf,
    /// Hash of the manifest RA loaded; any change means a new crate graph.
    pub manifest_hash: String,
    ready_deadline: Instant,
    quiescent: bool,
    health: String,
    health_message: String,
    primed: bool,
    next_id: i64,
    pub requests: u64,
    calls: u64,
    pub vfs: OverlayVfs,
    pub stale_discarded: u64,
    pub last_rss_kib: Option<u64>,
}

impl std::fmt::Debug for Inbound {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Inbound::Msg(_) => f.write_str("Msg"),
            Inbound::Closed(m) => write!(f, "Closed({m})"),
        }
    }
}

impl RaDaemon {
    /// Spawn `rust-analyzer` rooted at `root` and complete the `initialize` handshake.
    pub(crate) fn spawn(
        bin: &Path,
        root: &Path,
        init_options: &Value,
        manifest_hash: String,
        cfg: &RaConfig,
    ) -> Result<Self, RaError> {
        if std::env::var_os("SACE_RS_RA_TRACE").is_some() {
            eprintln!("[ra] spawn {} in {}", bin.display(), root.display());
        }
        let mut cmd = sace_host::command(bin);
        cmd.current_dir(root)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(if std::env::var_os("SACE_RS_RA_TRACE").is_some() {
                Stdio::inherit()
            } else {
                Stdio::null()
            });
        for k in crate::check::CARGO_ENV_SCRUB {
            cmd.env_remove(k);
        }
        let mut child = cmd
            .spawn()
            .map_err(|e| RaError::Fault(format!("cannot spawn `{}`: {e}", bin.display())))?;
        let (Some(stdin), Some(stdout)) = (child.stdin.take(), child.stdout.take()) else {
            let _ = child.kill();
            let _ = child.wait();
            return Err(RaError::Fault("rust-analyzer pipes unavailable".into()));
        };
        let (tx, rx) = channel();
        std::thread::spawn(move || {
            let mut r = BufReader::new(stdout);
            loop {
                let msg = match read_frame(&mut r) {
                    Ok(Some(bytes)) => match serde_json::from_slice::<Value>(&bytes) {
                        Ok(v) => Inbound::Msg(v),
                        Err(e) => Inbound::Closed(format!("bad JSON from rust-analyzer: {e}")),
                    },
                    Ok(None) => Inbound::Closed("rust-analyzer closed its stdout".into()),
                    Err(e) => Inbound::Closed(format!("rust-analyzer framing error: {e}")),
                };
                let last = matches!(msg, Inbound::Closed(_));
                if tx.send(msg).is_err() || last {
                    break;
                }
            }
        });
        let pid = child.id();
        let mut d = RaDaemon {
            child,
            stdin,
            rx,
            pid,
            root: root.to_path_buf(),
            manifest_hash,
            ready_deadline: now() + cfg.init_timeout,
            quiescent: false,
            health: "ok".into(),
            health_message: String::new(),
            primed: false,
            next_id: 1,
            requests: 0,
            calls: 0,
            vfs: OverlayVfs::new(cfg.max_vfs_overlays),
            stale_discarded: 0,
            last_rss_kib: None,
        };
        let root_uri = path_to_uri(root);
        let id = d.send_request(
            "initialize",
            &json!({
                "processId": std::process::id(),
                "rootUri": root_uri,
                "workspaceFolders": [{ "uri": root_uri, "name": "sace-mirror" }],
                "capabilities": {
                    "experimental": { "serverStatusNotification": true },
                    "textDocument": {
                        "diagnostic": { "dynamicRegistration": false },
                        "publishDiagnostics": { "versionSupport": true },
                        "synchronization": { "dynamicRegistration": false },
                    },
                    "workspace": { "configuration": false },
                    "window": { "workDoneProgress": false },
                },
                "initializationOptions": init_options,
            }),
        )?;
        let deadline = d.ready_deadline;
        let resp = d.await_response(id, deadline)?;
        if let Some(err) = resp.get("error") {
            return Err(RaError::Fault(format!("initialize failed: {err}")));
        }
        if resp["result"]["capabilities"]
            .get("diagnosticProvider")
            .is_none_or(Value::is_null)
        {
            return Err(RaError::Fault(
                "this rust-analyzer has no pull-diagnostics support (diagnosticProvider)".into(),
            ));
        }
        d.notify("initialized", &json!({}))?;
        Ok(d)
    }

    pub(crate) fn pid(&self) -> u32 {
        self.pid
    }

    fn send(&mut self, msg: &Value) -> Result<(), RaError> {
        if std::env::var_os("SACE_RS_RA_TRACE").is_some() {
            let t = msg.to_string();
            eprintln!("[ra ->] {}", &t[..t.len().min(400)]);
        }
        self.stdin
            .write_all(&encode_frame(msg))
            .and_then(|()| self.stdin.flush())
            .map_err(|e| RaError::Fault(format!("write to rust-analyzer failed: {e}")))
    }

    fn notify(&mut self, method: &str, params: &Value) -> Result<(), RaError> {
        self.send(&json!({ "jsonrpc": "2.0", "method": method, "params": params }))
    }

    fn send_request(&mut self, method: &str, params: &Value) -> Result<i64, RaError> {
        let id = self.next_id;
        self.next_id += 1;
        self.requests += 1;
        self.send(&json!({ "jsonrpc": "2.0", "id": id, "method": method, "params": params }))?;
        Ok(id)
    }

    fn pump(&mut self, deadline: Instant) -> Result<Pumped, RaError> {
        let wait = deadline.saturating_duration_since(now());
        let msg = match self.rx.recv_timeout(wait) {
            Ok(Inbound::Msg(v)) => {
                if std::env::var_os("SACE_RS_RA_TRACE").is_some() {
                    let t = v.to_string();
                    eprintln!("[ra <-] {}", &t[..t.len().min(400)]);
                }
                v
            }
            Ok(Inbound::Closed(m)) => return Err(RaError::Fault(m)),
            Err(RecvTimeoutError::Timeout) => return Ok(Pumped::Timeout),
            Err(RecvTimeoutError::Disconnected) => {
                return Err(RaError::Fault("rust-analyzer reader disconnected".into()));
            }
        };
        let method = msg.get("method").and_then(Value::as_str);
        match (method, msg.get("id")) {
            (Some(_), Some(id)) => {
                // Server → client request (we advertise almost nothing); answer so RA never waits.
                let id = id.clone();
                self.send(&json!({ "jsonrpc": "2.0", "id": id, "result": null }))?;
                Ok(Pumped::Other)
            }
            (Some("experimental/serverStatus"), None) => {
                let p = &msg["params"];
                self.quiescent = p["quiescent"].as_bool().unwrap_or(false);
                self.health = p["health"].as_str().unwrap_or("ok").to_string();
                self.health_message = p["message"].as_str().unwrap_or("").to_string();
                Ok(Pumped::Other)
            }
            (Some("textDocument/publishDiagnostics"), None) => {
                // Verdicts come from pull diagnostics only; pushes are gated and dropped.
                let uri = msg["params"]["uri"].as_str().unwrap_or("");
                let key = uri
                    .strip_prefix(&path_to_uri(&self.root))
                    .map(|r| r.trim_start_matches('/').to_string())
                    .unwrap_or_default();
                if !self
                    .vfs
                    .gate
                    .accepts(&key, msg["params"]["version"].as_i64())
                {
                    self.stale_discarded += 1;
                }
                Ok(Pumped::Other)
            }
            (Some(_), None) => Ok(Pumped::Other),
            (None, _) => Ok(Pumped::Response(msg)),
        }
    }

    fn await_response(&mut self, id: i64, deadline: Instant) -> Result<Value, RaError> {
        loop {
            match self.pump(deadline)? {
                Pumped::Response(v) if v["id"].as_i64() == Some(id) => return Ok(v),
                Pumped::Response(_) | Pumped::Other => {}
                Pumped::Timeout => {
                    return Err(RaError::Fault(format!("no response to request {id}")));
                }
            }
        }
    }

    /// Wait (until the init deadline at most) for the workspace to be loaded and RA quiescent.
    pub(crate) fn wait_ready(&mut self) -> Result<(), RaError> {
        let deadline = self.ready_deadline;
        loop {
            if self.health == "error" {
                return Err(RaError::Fault(format!(
                    "rust-analyzer health=error: {}",
                    self.health_message
                )));
            }
            if self.quiescent {
                return Ok(());
            }
            if let Pumped::Timeout = self.pump(deadline)? {
                return Err(RaError::NotReady("workspace still loading".into()));
            }
        }
    }

    pub(crate) fn health_ok(&self) -> bool {
        self.health == "ok"
    }

    pub(crate) fn health_summary(&self) -> String {
        format!("{} {}", self.health, self.health_message)
    }

    /// Synchronise the overlay, then pull diagnostics for every file in `files` (rel paths under
    /// the root). Returns the raw LSP diagnostics per file.
    pub(crate) fn diagnostics(
        &mut self,
        want: &BTreeMap<String, String>,
        base: &mut dyn FnMut(&str) -> Option<String>,
        files: &[String],
        cfg: &RaConfig,
    ) -> Result<BTreeMap<String, Vec<Value>>, RaError> {
        self.calls += 1;
        let actions = self.vfs.plan(want, base).map_err(|e| match e {
            PlanError::Restart(m) => RaError::Fault(m),
            PlanError::OverCap(n) => RaError::Unsuitable(format!(
                "{n} files differ from disk (SACE_RS_RA_MAX_VFS_OVERLAYS = {})",
                self.vfs.cap
            )),
        })?;
        let uri = |rel: &str, root: &Path| path_to_uri(&root.join(rel));
        for a in actions {
            let root = self.root.clone();
            match a {
                VfsAction::Open { rel, version, text } => self.notify(
                    "textDocument/didOpen",
                    &json!({ "textDocument": {
                        "uri": uri(&rel, &root), "languageId": "rust", "version": version, "text": text
                    }}),
                )?,
                VfsAction::Change { rel, version, text } => self.notify(
                    "textDocument/didChange",
                    &json!({
                        "textDocument": { "uri": uri(&rel, &root), "version": version },
                        "contentChanges": [{ "text": text }],
                    }),
                )?,
                VfsAction::Close { rel } => self.notify(
                    "textDocument/didClose",
                    &json!({ "textDocument": { "uri": uri(&rel, &root) } }),
                )?,
            }
        }
        // The first pull after spawn type-checks the sysroot: budget it under the init deadline.
        let deadline = if self.primed {
            now() + cfg.timeout
        } else {
            self.ready_deadline.max(now() + cfg.timeout)
        };
        let mut pending: BTreeMap<i64, (String, u32)> = BTreeMap::new();
        for rel in files {
            let root = self.root.clone();
            let id = self.send_request(
                "textDocument/diagnostic",
                &json!({ "textDocument": { "uri": uri(rel, &root) } }),
            )?;
            pending.insert(id, (rel.clone(), 0));
        }
        let mut out: BTreeMap<String, Vec<Value>> = BTreeMap::new();
        while !pending.is_empty() {
            let resp = match self.pump(deadline)? {
                Pumped::Response(v) => v,
                Pumped::Other => continue,
                Pumped::Timeout => {
                    let msg = format!("{} diagnostic pulls timed out", pending.len());
                    return Err(if self.primed {
                        RaError::Fault(msg)
                    } else {
                        RaError::NotReady(format!("priming: {msg}"))
                    });
                }
            };
            let Some((rel, attempts)) = resp["id"].as_i64().and_then(|id| pending.remove(&id))
            else {
                continue; // answer to an abandoned request: never used
            };
            if let Some(err) = resp.get("error") {
                let code = err["code"].as_i64().unwrap_or(0);
                // ContentModified / ServerCancelled / RequestCancelled: RA asks for a retry.
                if matches!(code, -32802..=-32800) && attempts < MAX_RETRIES {
                    let root = self.root.clone();
                    let id = self.send_request(
                        "textDocument/diagnostic",
                        &json!({ "textDocument": { "uri": uri(&rel, &root) } }),
                    )?;
                    pending.insert(id, (rel, attempts + 1));
                    continue;
                }
                return Err(RaError::Fault(format!("diagnostic pull for {rel}: {err}")));
            }
            let result = &resp["result"];
            if result["kind"].as_str() != Some("full") {
                return Err(RaError::Fault(format!(
                    "unexpected diagnostic report for {rel}: {result}"
                )));
            }
            out.insert(rel, result["items"].as_array().cloned().unwrap_or_default());
        }
        self.primed = true;
        Ok(out)
    }

    /// Request/RSS budget check (`invMemoryAndProcessBounded`). `Some(reason)` = recycle now.
    pub(crate) fn over_budget(&mut self, cfg: &RaConfig) -> Option<String> {
        if self.requests >= cfg.max_requests {
            return Some(format!(
                "request budget reached ({} >= {})",
                self.requests, cfg.max_requests
            ));
        }
        if self.calls == 1
            || self.calls.is_multiple_of(RSS_SAMPLE_EVERY)
            || cfg!(target_os = "linux")
        {
            self.last_rss_kib = rss_kib(self.pid);
        }
        match self.last_rss_kib {
            Some(rss) if rss > cfg.max_rss_kib => Some(format!(
                "RSS budget exceeded ({rss} KiB > {} KiB)",
                cfg.max_rss_kib
            )),
            _ => None,
        }
    }

    /// Graceful `shutdown` + `exit`, then the `Drop` kill/wait fallback.
    pub(crate) fn shutdown(mut self) {
        let deadline = now() + Duration::from_secs(1);
        if let Ok(id) = self.send_request("shutdown", &Value::Null) {
            let _ = self.await_response(id, deadline);
            let _ = self.notify("exit", &Value::Null);
        }
        while now() < deadline {
            if matches!(self.child.try_wait(), Ok(Some(_))) {
                break;
            }
            std::thread::sleep(Duration::from_millis(10));
        }
    }
}

impl Drop for RaDaemon {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// Resident set size of `pid` in KiB (on Windows its working set, from `tasklist`).
pub(crate) fn rss_kib(pid: u32) -> Option<u64> {
    if cfg!(windows) {
        let out = sace_host::command("tasklist")
            .args(["/FI", &format!("PID eq {pid}"), "/FO", "CSV", "/NH"])
            .stdin(Stdio::null())
            .stderr(Stdio::null())
            .output()
            .ok()?;
        return tasklist_mem_kib(&String::from_utf8_lossy(&out.stdout));
    }
    if cfg!(target_os = "linux")
        && let Ok(s) = std::fs::read_to_string(format!("/proc/{pid}/status"))
    {
        return s
            .lines()
            .find_map(|l| l.strip_prefix("VmRSS:"))
            .and_then(|v| v.trim().trim_end_matches("kB").trim().parse().ok());
    }
    let out = sace_host::command("ps")
        .args(["-o", "rss=", "-p", &pid.to_string()])
        .stdin(Stdio::null())
        .stderr(Stdio::null())
        .output()
        .ok()?;
    String::from_utf8_lossy(&out.stdout).trim().parse().ok()
}

/// The `Mem Usage` column (KiB) of a `tasklist /FO CSV /NH` row such as
/// `"rust-analyzer.exe","4242","Console","1","17,896 K"`. Only its digits are kept, because the
/// thousands separator depends on the locale. `None` when no process matched (an `INFO:` line).
fn tasklist_mem_kib(csv: &str) -> Option<u64> {
    let row = csv.lines().find(|l| l.starts_with('"'))?;
    let mem = row
        .trim_end()
        .trim_end_matches('"')
        .rsplit("\",\"")
        .next()?;
    let digits: String = mem.chars().filter(char::is_ascii_digit).collect();
    digits.parse().ok()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn frames_round_trip_back_to_back_and_reject_garbage() {
        let a = json!({ "jsonrpc": "2.0", "id": 1, "result": { "x": "€ ✓" } });
        let b = json!({ "jsonrpc": "2.0", "method": "n" });
        let mut bytes = encode_frame(&a);
        bytes.extend(encode_frame(&b));
        let text = String::from_utf8(encode_frame(&a)).unwrap();
        assert!(text.starts_with(&format!("Content-Length: {}\r\n\r\n", a.to_string().len())));
        let mut r = std::io::Cursor::new(bytes);
        let got_a: Value = serde_json::from_slice(&read_frame(&mut r).unwrap().unwrap()).unwrap();
        let got_b: Value = serde_json::from_slice(&read_frame(&mut r).unwrap().unwrap()).unwrap();
        assert_eq!((got_a, got_b), (a, b));
        assert!(read_frame(&mut r).unwrap().is_none(), "clean EOF");

        let extra = b"content-length: 2\r\nContent-Type: application/vscode-jsonrpc\r\n\r\n{}";
        let mut r = std::io::Cursor::new(extra.to_vec());
        assert_eq!(read_frame(&mut r).unwrap().unwrap(), b"{}");
        for bad in [
            &b"Content-Length: 10\r\n\r\n{}"[..],
            b"Content-Length: 2\r\n",
            b"X: 1\r\n\r\n{}",
        ] {
            let mut r = std::io::Cursor::new(bad.to_vec());
            assert!(
                read_frame(&mut r).is_err(),
                "{}",
                String::from_utf8_lossy(bad)
            );
        }
    }

    #[test]
    fn uri_encoding() {
        assert_eq!(
            path_to_uri(Path::new("/tmp/a b/src/lib.rs")),
            "file:///tmp/a%20b/src/lib.rs"
        );
    }

    #[test]
    fn windows_drive_verbatim_and_unc_paths_become_rfc8089_file_uris() {
        let uri = |p| path_text_to_uri(p, true);
        assert_eq!(uri(r"C:\a b\src\lib.rs"), "file:///C:/a%20b/src/lib.rs");
        assert_eq!(uri(r"\\?\C:\ws\src\lib.rs"), "file:///C:/ws/src/lib.rs");
        assert_eq!(uri(r"\\server\share\lib.rs"), "file://server/share/lib.rs");
        assert_eq!(
            uri(r"\\?\UNC\server\share\lib.rs"),
            "file://server/share/lib.rs"
        );
        assert_eq!(uri("/tmp/x.rs"), "file:///tmp/x.rs");
        // Only the drive colon stays literal; a backslash is a separator on Windows alone.
        assert_eq!(uri(r"C:\a:b.rs"), "file:///C:/a%3Ab.rs");
        assert_eq!(
            path_text_to_uri(r"/tmp/a\b.rs", false),
            "file:///tmp/a%5Cb.rs"
        );
    }

    #[test]
    fn tasklist_csv_mem_usage_parses_across_locales_and_misses() {
        let row =
            |mem: &str| format!("\"rust-analyzer.exe\",\"4242\",\"Console\",\"1\",\"{mem}\"\r\n");
        assert_eq!(tasklist_mem_kib(&row("17,896 K")), Some(17_896));
        assert_eq!(tasklist_mem_kib(&row("1.234.567 K")), Some(1_234_567));
        assert_eq!(tasklist_mem_kib(&row("912 K")), Some(912));
        assert_eq!(
            tasklist_mem_kib("INFO: No tasks are running which match the specified criteria.\r\n"),
            None
        );
        assert_eq!(tasklist_mem_kib(""), None);
    }

    #[cfg(windows)]
    #[test]
    fn rss_of_this_process_is_sampled_on_windows() {
        assert!(rss_kib(std::process::id()).is_some_and(|kib| kib > 0));
    }

    #[test]
    fn version_gate_discards_stale_and_unversioned() {
        let mut g = VersionGate::default();
        assert!(!g.accepts("src/a.rs", Some(1)), "never sent");
        assert_eq!(g.next("src/a.rs"), 1);
        assert_eq!(g.next("src/a.rs"), 2);
        assert!(g.accepts("src/a.rs", Some(2)));
        assert!(!g.accepts("src/a.rs", Some(1)), "stale");
        assert!(!g.accepts("src/a.rs", Some(3)), "future");
        assert!(!g.accepts("src/a.rs", None), "unversioned");
    }

    fn base_of<'a>(m: &'a BTreeMap<&'a str, &'a str>) -> impl FnMut(&str) -> Option<String> + 'a {
        |rel| m.get(rel).map(|s| (*s).to_string())
    }

    fn want(pairs: &[(&str, &str)]) -> BTreeMap<String, String> {
        pairs
            .iter()
            .map(|(k, v)| ((*k).to_string(), (*v).to_string()))
            .collect()
    }

    #[test]
    fn vfs_opens_changes_noops_and_reverts_with_monotonic_versions() {
        let disk: BTreeMap<&str, &str> = [("src/a.rs", "A0"), ("src/b.rs", "B0")].into();
        let mut v = OverlayVfs::new(8);
        let acts = v
            .plan(&want(&[("src/a.rs", "A1")]), &mut base_of(&disk))
            .unwrap();
        assert_eq!(
            acts,
            vec![VfsAction::Open {
                rel: "src/a.rs".into(),
                version: 1,
                text: "A1".into()
            }]
        );
        assert!(
            v.plan(&want(&[("src/a.rs", "A1")]), &mut base_of(&disk))
                .unwrap()
                .is_empty()
        );
        let acts = v
            .plan(&want(&[("src/a.rs", "A2")]), &mut base_of(&disk))
            .unwrap();
        assert_eq!(
            acts,
            vec![VfsAction::Change {
                rel: "src/a.rs".into(),
                version: 2,
                text: "A2".into()
            }]
        );
        // Reverted to disk: a synchronous full-text change back to the base, never a didClose.
        let acts = v.plan(&want(&[]), &mut base_of(&disk)).unwrap();
        assert_eq!(
            acts,
            vec![VfsAction::Change {
                rel: "src/a.rs".into(),
                version: 3,
                text: "A0".into()
            }]
        );
        assert!(
            v.plan(&want(&[]), &mut base_of(&disk)).unwrap().is_empty(),
            "idempotent"
        );
        let acts = v
            .plan(&want(&[("src/a.rs", "A1")]), &mut base_of(&disk))
            .unwrap();
        assert_eq!(
            acts,
            vec![VfsAction::Change {
                rel: "src/a.rs".into(),
                version: 4,
                text: "A1".into()
            }]
        );
        assert_eq!(v.gate.current("src/a.rs"), Some(4));
    }

    #[test]
    fn vfs_memory_only_file_leaving_forces_restart_without_mutating_state() {
        let disk: BTreeMap<&str, &str> = [("src/a.rs", "A0")].into();
        let mut v = OverlayVfs::new(8);
        v.plan(
            &want(&[("src/new.rs", "N1"), ("src/a.rs", "A1")]),
            &mut base_of(&disk),
        )
        .unwrap();
        let err = v
            .plan(&want(&[("src/a.rs", "A2")]), &mut base_of(&disk))
            .unwrap_err();
        assert!(matches!(err, PlanError::Restart(_)), "{err:?}");
        assert_eq!(
            v.gate.current("src/a.rs"),
            Some(1),
            "no version consumed on error"
        );
        assert_eq!(v.open_count(), 2);
    }

    #[test]
    fn vfs_evicts_lru_base_equal_docs_and_refuses_over_cap() {
        let disk: BTreeMap<&str, &str> =
            [("a", "a0"), ("b", "b0"), ("c", "c0"), ("d", "d0")].into();
        let mut v = OverlayVfs::new(2);
        v.plan(&want(&[("a", "a1"), ("b", "b1")]), &mut base_of(&disk))
            .unwrap();
        v.plan(&want(&[("b", "b1")]), &mut base_of(&disk)).unwrap(); // `a` reverted, base-equal
        let acts = v
            .plan(&want(&[("b", "b1"), ("c", "c1")]), &mut base_of(&disk))
            .unwrap();
        assert_eq!(
            acts,
            vec![
                VfsAction::Open {
                    rel: "c".into(),
                    version: 1,
                    text: "c1".into()
                },
                VfsAction::Close { rel: "a".into() },
            ]
        );
        assert_eq!(v.open_count(), 2);
        let err = v
            .plan(
                &want(&[("b", "b1"), ("c", "c1"), ("d", "d1")]),
                &mut base_of(&disk),
            )
            .unwrap_err();
        assert_eq!(err, PlanError::OverCap(3));
        assert_eq!(v.open_count(), 2, "state untouched on refusal");
        // A closed document that comes back is reopened with a fresh, higher version.
        let acts = v.plan(&want(&[("a", "a2")]), &mut base_of(&disk)).unwrap();
        assert!(acts.contains(&VfsAction::Open {
            rel: "a".into(),
            version: 3,
            text: "a2".into()
        }));
    }
}

#[cfg(test)]
mod config_tests {
    use super::*;

    fn cfg(pairs: &[(&str, &str)]) -> RaConfig {
        let map: BTreeMap<String, String> = pairs
            .iter()
            .map(|(k, v)| ((*k).to_string(), (*v).to_string()))
            .collect();
        RaConfig::from_lookup(|var| map.get(var).cloned())
    }

    #[test]
    fn budgets_default_when_unset_or_garbage() {
        let d = cfg(&[]);
        assert_eq!(d.init_timeout, Duration::from_secs(15));
        assert_eq!(d.timeout, Duration::from_secs(5));
        assert_eq!(d.max_requests, 500);
        assert_eq!(d.max_rss_kib, 1024 * 1024);
        assert_eq!(d.max_vfs_overlays, MAX_VFS_OVERLAYS);
        assert_eq!(
            MAX_VFS_OVERLAYS, 256,
            "large workspaces get a 256-document default"
        );
        let garbage = cfg(&[
            ("SACE_RS_RA_INIT_TIMEOUT_MS", "soon"),
            ("SACE_RS_RA_MAX_RSS_MIB", "-3"),
            ("SACE_RS_RA_MAX_VFS_OVERLAYS", "lots"),
        ]);
        assert_eq!(garbage, d, "unparsable values keep the defaults");
    }

    #[test]
    fn budgets_are_read_from_their_variables() {
        let c = cfg(&[
            ("SACE_RS_RA_INIT_TIMEOUT_MS", " 60000 "),
            ("SACE_RS_RA_TIMEOUT_MS", "250"),
            ("SACE_RS_RA_MAX_REQUESTS", "7"),
            ("SACE_RS_RA_MAX_RSS_MIB", "4096"),
            ("SACE_RS_RA_MAX_VFS_OVERLAYS", "1024"),
        ]);
        assert_eq!(c.init_timeout, Duration::from_mins(1));
        assert_eq!(c.timeout, Duration::from_millis(250));
        assert_eq!(c.max_requests, 7);
        assert_eq!(c.max_rss_kib, 4096 * 1024);
        assert_eq!(c.max_vfs_overlays, 1024);
        assert_eq!(
            cfg(&[("SACE_RS_RA_MAX_VFS_OVERLAYS", "0")]).max_vfs_overlays,
            1,
            "a zero cap is clamped to one document"
        );
    }

    #[test]
    fn overlay_cap_bounds_the_vfs_plan() {
        let c = cfg(&[("SACE_RS_RA_MAX_VFS_OVERLAYS", "2")]);
        let mut v = OverlayVfs::new(c.max_vfs_overlays);
        let want: BTreeMap<String, String> = (0..3)
            .map(|i| (format!("src/f{i}.rs"), format!("edited {i}")))
            .collect();
        let mut base = |_: &str| Some("disk".to_string());
        assert!(matches!(
            v.plan(&want, &mut base),
            Err(PlanError::OverCap(3))
        ));
        let two: BTreeMap<String, String> = want.into_iter().take(2).collect();
        assert!(v.plan(&two, &mut base).is_ok());
    }
}
