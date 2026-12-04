//! Generic language-agnostic stdio JSON-RPC `LanguageAdapter` client (SACE v3 §3).
//!
//! Spawns any external language adapter sidecar (TypeScript, Go, Python, Java, Rust, etc.)
//! over stdin/stdout so `sace-engine` stays 100% language-agnostic.
//!
//! The sidecar is SUPERVISED (issue #100, `models/remote_worker_pool.qnt`,
//! `proofs/SACE/RemoteWorkerPool.lean`): a broken pipe, unexpected EOF, read error or garbled
//! reply retires the child (reaped), and a fresh one is spawned from the same command line at
//! `generation + 1` with a bounded exponential backoff, so the slot never wedges on `Broken pipe`.
//! Replies are only ever read from the CURRENT generation's pipe (generation fence). Pure,
//! idempotent AST calls are retried once on the fresh generation; `validate_scoped` never is: it
//! fails closed with an `Error` diagnostic naming the crash.
//!
//! Each child's stdout is drained by a dedicated reader thread into a channel, so a bounded
//! call (the startup `validation_auxiliary_files` probe, issue #167) can give up after a
//! deadline: a sidecar that stalls with its stdout open is killed and reaped instead of wedging
//! repository startup forever.

pub mod conventions;

use sace_engine::{
    CompatClass, ContainerMoveRequest, InMemoryParseError, LanguageAdapter, MovePlan, ParsedSymbol,
    SoundnessMode, SymbolAnalysis,
};
use sace_model::{
    ContainerId, Contract, DependencyEdge, Diagnostic, ProjectedContainer, Snapshot, SymbolId,
    SymbolVersion,
};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, BufRead, BufReader, Write};
use std::process::{Child, ChildStdin, ChildStdout, Stdio};
use std::sync::atomic::{AtomicU32, AtomicU64, Ordering};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError};
use std::sync::{Mutex, MutexGuard};
use std::thread::JoinHandle;
use std::time::Duration;

#[derive(Debug, Serialize)]
struct RpcRequest<'a, P: Serialize> {
    id: u64,
    method: &'a str,
    params: P,
}

#[derive(Debug, Deserialize)]
struct RpcResponse {
    #[expect(
        dead_code,
        reason = "JSON-RPC wire field: deserialized for protocol fidelity, responses are matched in order"
    )]
    id: u64,
    ok: bool,
    result: Option<Value>,
    error: Option<String>,
}

struct ProcessPipe {
    child: Child,
    /// `None` once closed: `Drop` closes stdin first so the sidecar sees EOF.
    stdin: Option<ChildStdin>,
    /// Reply lines drained from the child's stdout by `reader` (disconnected on EOF), so a
    /// bounded call can `recv_timeout` instead of blocking forever in `read_line`.
    replies: Receiver<io::Result<String>>,
    /// The stdout reader thread: joined on drop, or detached if a grandchild that inherited the
    /// stdout pipe keeps it open after the child is reaped.
    reader: Option<JoinHandle<()>>,
    next_id: u64,
    /// Supervisor generation this child was spawned as (its replies are only read while it is
    /// the slot's current generation).
    generation: u64,
    /// End of the last round trip, or child start if no request has finished yet.
    last_used: std::time::Instant,
}

/// Grace period for a sidecar to exit on stdin EOF: `EXIT_POLLS` x `EXIT_POLL_INTERVAL` (150 ms).
const EXIT_POLLS: u32 = 15;

const EXIT_POLL_INTERVAL: Duration = Duration::from_millis(10);

impl Drop for ProcessPipe {
    /// Close stdin first and give the sidecar a short, bounded grace period to see EOF and run its
    /// own cleanup (the TS adapter deletes its `sace-tsgo-*` overlay dir), then fall back to SIGKILL.
    /// The stdout reader is joined only once it has finished (bounded), never blocking on a pipe a
    /// grandchild still holds open.
    fn drop(&mut self) {
        drop(self.stdin.take());
        if !self.exited_within_grace() {
            let _ = self.child.kill();
            let _ = self.child.wait();
        }
        self.join_reader();
    }
}

impl ProcessPipe {
    // Idle time is local to the operating-system child and never enters graph state.
    #[expect(
        clippy::disallowed_methods,
        reason = "sidecar idle time uses a process-local monotonic clock"
    )]
    fn now() -> std::time::Instant {
        std::time::Instant::now()
    }

    /// Poll for the child's exit for at most `EXIT_POLLS` x `EXIT_POLL_INTERVAL`; `true` once it
    /// has been reaped.
    fn exited_within_grace(&mut self) -> bool {
        for _ in 0..EXIT_POLLS {
            match self.child.try_wait() {
                Ok(Some(_)) => return true,
                Ok(None) => std::thread::sleep(EXIT_POLL_INTERVAL),
                Err(_) => return false,
            }
        }
        false
    }

    /// Join the stdout reader if it finishes within the grace period. Otherwise a grandchild still
    /// holds the stdout pipe open: detach the thread (it exits once that last writer closes the
    /// pipe, or on its next line since the receiver is gone) rather than hang the caller.
    fn join_reader(&mut self) {
        let Some(reader) = self.reader.take() else {
            return;
        };
        for _ in 0..EXIT_POLLS {
            if reader.is_finished() {
                let _ = reader.join();
                return;
            }
            std::thread::sleep(EXIT_POLL_INTERVAL);
        }
    }
}

/// Forward every reply line of a child's `stdout` to `tx` until EOF, a read error, or the
/// receiving [`ProcessPipe`] is gone. EOF is signalled by dropping `tx` (the receiver then sees
/// `Disconnected`).
fn pump_stdout(stdout: ChildStdout, tx: &mpsc::Sender<io::Result<String>>) {
    let mut reader = BufReader::new(stdout);
    loop {
        let mut line = String::new();
        match reader.read_line(&mut line) {
            Ok(0) => return,
            Ok(_) => {
                if tx.send(Ok(line)).is_err() {
                    return;
                }
            }
            Err(e) => {
                let _ = tx.send(Err(e));
                return;
            }
        }
    }
}

/// Spawn attempts per respawn before the slot reports the failure (the NEXT call retries again,
/// so a slot is never permanently wedged).
const RESPAWN_ATTEMPTS: u32 = 4;

/// First backoff step of a crash loop (doubled per consecutive crash, see [`respawn_backoff`]).
const RESPAWN_BACKOFF_BASE: Duration = Duration::from_millis(10);

/// Cap of the backoff doubling: at most `RESPAWN_BACKOFF_BASE << 6` (640 ms) between spawns.
const MAX_BACKOFF_SHIFT: u32 = 6;

/// Delay before a respawn: none for the first crash after a healthy call (immediate recovery),
/// then `10 ms, 20 ms, 40 ms, ...` capped at `RESPAWN_BACKOFF_BASE << MAX_BACKOFF_SHIFT`.
fn respawn_backoff(streak: u32) -> Duration {
    if streak == 0 {
        return Duration::ZERO;
    }
    RESPAWN_BACKOFF_BASE.saturating_mul(1_u32 << (streak - 1).min(MAX_BACKOFF_SHIFT))
}

/// Pure, idempotent sidecar methods: a call that lost its child is transparently retried ONCE on
/// the respawned generation. `validate_scoped` (soundness critical) and unknown raw methods are
/// never retried: they fail closed instead.
fn retry_safe(method: &str) -> bool {
    matches!(
        method,
        "parse_symbol"
            | "analyze_symbol"
            | "project_container"
            | "impacted"
            | "plan_move_containers"
            | "compute_derived_writes"
            | "classify_compat"
            | "rename_symbol_body"
            | "import_repo"
            | "import_files"
            | "parse_in_memory"
            | "validation_auxiliary_files"
            | "validation_referenced_paths"
    )
}

/// Whether an `ok: false` reply says the sidecar has no such method (every bundled sidecar
/// answers `unknown method: <name>`; JSON-RPC style servers say `method not found` / `-32601`).
fn is_unknown_method(message: &str) -> bool {
    let message = message.to_ascii_lowercase();
    [
        "unknown method",
        "unsupported method",
        "method not found",
        "-32601",
    ]
    .iter()
    .any(|marker| message.contains(marker))
}

/// The command line a slot respawns from (identical for every generation).
#[derive(Debug, Clone)]
struct SpawnConfig {
    program: String,
    args: Vec<String>,
    envs: Vec<(String, String)>,
}

impl SpawnConfig {
    /// Start one child as `generation`, with a dedicated thread draining its stdout.
    fn spawn_child(&self, generation: u64) -> Result<ProcessPipe, String> {
        let program = if cfg!(windows) {
            if let Some((_, path)) = self
                .envs
                .iter()
                .rev()
                .find(|(key, _)| key.eq_ignore_ascii_case("PATH"))
            {
                sace_host::find_program(
                    &self.program,
                    None,
                    Some(std::ffi::OsStr::new(path)),
                    self.envs
                        .iter()
                        .rev()
                        .find(|(key, _)| key.eq_ignore_ascii_case("PATHEXT"))
                        .map(|(_, value)| value.clone())
                        .or_else(|| std::env::var("PATHEXT").ok())
                        .as_deref(),
                    true,
                    std::path::Path::is_file,
                )
            } else {
                sace_host::resolve_program(&self.program, None)
            }
        } else {
            None
        };
        let mut cmd = sace_host::command(
            program
                .as_deref()
                .unwrap_or_else(|| std::path::Path::new(&self.program)),
        );
        cmd.args(&self.args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit());
        for (k, v) in &self.envs {
            cmd.env(k, v);
        }
        let mut child = cmd
            .spawn()
            .map_err(|e| format!("failed to spawn adapter `{}`: {e}", self.program))?;
        let (Some(stdin), Some(stdout)) = (child.stdin.take(), child.stdout.take()) else {
            let _ = child.kill();
            let _ = child.wait();
            return Err(format!(
                "failed to open the pipes of adapter `{}`",
                self.program
            ));
        };
        let (tx, replies) = mpsc::channel();
        let reader = match std::thread::Builder::new()
            .name(format!("sace-adapter-stdout-{}", child.id()))
            .spawn(move || pump_stdout(stdout, &tx))
        {
            Ok(handle) => handle,
            Err(e) => {
                drop(stdin);
                let _ = child.kill();
                let _ = child.wait();
                return Err(format!(
                    "failed to start the stdout reader of adapter `{}`: {e}",
                    self.program
                ));
            }
        };
        Ok(ProcessPipe {
            child,
            stdin: Some(stdin),
            replies,
            reader: Some(reader),
            next_id: 1,
            generation,
            last_used: ProcessPipe::now(),
        })
    }
}

/// Supervisor state of one sidecar slot (guarded by the adapter's mutex).
struct Supervised {
    /// The live child, if the slot has started and has not been reaped or retired.
    pipe: Option<ProcessPipe>,
    /// Generation of the current (or last) child. The first child is generation zero.
    generation: u64,
    started: bool,
    /// Consecutive crashes without a healthy round trip in between (drives the backoff).
    crash_streak: u32,
}

/// Why one round trip (or supervised call) failed.
enum CallError {
    /// The sidecar answered `ok: false` (or nothing was written): the pipe is still in sync.
    Adapter(String),
    /// Broken pipe, EOF, read error or a garbled reply: the child is dead or desynchronised and
    /// must be retired (its pipe may still hold a stale reply).
    Crashed(String),
    /// No reply within a bounded call's deadline: the child is stalled (or its late reply would
    /// desynchronise the pipe), so it is killed and reaped, never retried on the same call.
    TimedOut(String),
}

impl CallError {
    fn into_message(self) -> String {
        match self {
            Self::Adapter(msg) | Self::Crashed(msg) | Self::TimedOut(msg) => msg,
        }
    }
}

/// Last state observed by a stdio supervisor.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[repr(u8)]
pub enum StdioHealthState {
    Sleeping,
    Healthy,
    Respawning,
    Unavailable,
}

impl StdioHealthState {
    pub const fn name(self) -> &'static str {
        match self {
            Self::Sleeping => "sleeping",
            Self::Healthy => "healthy",
            Self::Respawning => "respawning",
            Self::Unavailable => "unavailable",
        }
    }
}

/// A nonblocking view of one stdio adapter's last observed supervisor state.
#[derive(Clone, Debug)]
pub struct StdioHealth(std::sync::Arc<std::sync::atomic::AtomicU8>);

impl StdioHealth {
    fn new() -> Self {
        Self(std::sync::Arc::new(std::sync::atomic::AtomicU8::new(
            StdioHealthState::Sleeping as u8,
        )))
    }

    fn set(&self, state: StdioHealthState) {
        self.0.store(state as u8, Ordering::Release);
    }

    /// Read health without locking or sending an RPC to a busy worker.
    pub fn status(&self) -> StdioHealthState {
        match self.0.load(Ordering::Acquire) {
            value if value == StdioHealthState::Sleeping as u8 => StdioHealthState::Sleeping,
            value if value == StdioHealthState::Healthy as u8 => StdioHealthState::Healthy,
            value if value == StdioHealthState::Respawning as u8 => StdioHealthState::Respawning,
            _ => StdioHealthState::Unavailable,
        }
    }
}

/// Default deadline of the startup `validation_auxiliary_files` probe (issue #167): long enough
/// for a cold sidecar to answer, short enough that a stalled one never wedges repository startup.
/// Override per adapter with [`StdioAdapter::with_probe_timeout`].
pub const DEFAULT_PROBE_TIMEOUT: Duration = Duration::from_secs(5);

/// Environment variable bounding every non-probe sidecar RPC, in milliseconds (#281); `0`
/// disables the bound. Unset or unparsable means [`DEFAULT_RPC_TIMEOUT`].
pub const RPC_TIMEOUT_ENV: &str = "SACE_ADAPTER_RPC_TIMEOUT_MS";

/// Default bound of a non-probe sidecar RPC (#281): a hung sidecar used to wedge its worker
/// slot, and every request queued behind it, forever. A call that misses it kills and reaps the
/// worker and fails closed; the NEXT call respawns a fresh one.
pub const DEFAULT_RPC_TIMEOUT: Duration = Duration::from_mins(2);

/// The non-probe RPC bound for a raw [`RPC_TIMEOUT_ENV`] value (`None` = unbounded).
fn parse_rpc_timeout(raw: Option<&str>) -> Option<Duration> {
    match raw.map(str::trim).filter(|raw| !raw.is_empty()) {
        None => Some(DEFAULT_RPC_TIMEOUT),
        Some(raw) => match raw.parse::<u64>() {
            Ok(0) => None,
            Ok(ms) => Some(Duration::from_millis(ms)),
            Err(_) => Some(DEFAULT_RPC_TIMEOUT),
        },
    }
}

/// Supervised subprocess JSON-RPC client implementing [`LanguageAdapter`] for any external
/// sidecar (see the crate docs for the respawn / generation-fence protocol).
pub struct StdioAdapter {
    language: String,
    mode: SoundnessMode,
    auxiliary_files: std::sync::Arc<std::sync::OnceLock<Vec<String>>>,
    declared_auxiliary_files: Vec<String>,
    /// Set once the sidecar answers `validation_referenced_paths` with `ok: false` (a sidecar
    /// without the method): it is never asked again.
    referenced_paths_unsupported: std::sync::atomic::AtomicBool,
    /// Set once the sidecar answers `parse_in_memory` as an unknown method (an older or other
    /// sidecar): it is never asked again and callers take the scratch-root `import_files` path.
    in_memory_parse_unsupported: std::sync::atomic::AtomicBool,
    config: SpawnConfig,
    state: Mutex<Supervised>,
    /// Lock-free mirror of `Supervised::generation` (readable while a call is in flight).
    generation: AtomicU64,
    /// Lock-free mirror of the live child's pid (`0` = no live child).
    child_pid: AtomicU32,
    /// Last use in process-local monotonic milliseconds, plus one (`0` = never started).
    last_used_ms: AtomicU64,
    health: StdioHealth,
    /// Deadline of the startup `validation_auxiliary_files` probe (issue #167).
    probe_timeout: Duration,
    /// Deadline of every other RPC (#281; `None` = unbounded), from [`RPC_TIMEOUT_ENV`].
    rpc_timeout: Option<Duration>,
}

impl std::fmt::Debug for StdioAdapter {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("StdioAdapter")
            .field("language", &self.language)
            .field("mode", &self.mode)
            .field("generation", &self.generation())
            .field("child_pid", &self.child_pid())
            .finish_non_exhaustive()
    }
}

impl StdioAdapter {
    /// Spawn a language adapter sidecar command (e.g. `("node", &["adapters/ts/dist/index.js"])`).
    pub fn spawn(
        language: impl Into<String>,
        mode: SoundnessMode,
        program: &str,
        args: &[&str],
    ) -> Result<Self, String> {
        Self::spawn_with_env(language, mode, program, args, &[])
    }

    /// Spawn a language adapter sidecar command with additional environment variables. The
    /// command line is kept: every respawn starts an identical child.
    pub fn spawn_with_env(
        language: impl Into<String>,
        mode: SoundnessMode,
        program: &str,
        args: &[&str],
        envs: &[(&str, &str)],
    ) -> Result<Self, String> {
        let mut adapter = Self::lazy_with_env(language, mode, program, args, envs);
        let pipe = adapter.config.spawn_child(0)?;
        let pid = pipe.child.id();
        adapter.state = Mutex::new(Supervised {
            pipe: Some(pipe),
            generation: 0,
            started: true,
            crash_streak: 0,
        });
        adapter.child_pid.store(pid, Ordering::Release);
        adapter.record_use();
        adapter.health.set(StdioHealthState::Healthy);
        Ok(adapter)
    }

    /// Configure a sidecar without spawning it. The slot mutex serializes the first RPC and
    /// any later wake-up, so callers of a cold slot share one child.
    pub fn lazy_with_env(
        language: impl Into<String>,
        mode: SoundnessMode,
        program: &str,
        args: &[&str],
        envs: &[(&str, &str)],
    ) -> Self {
        let config = SpawnConfig {
            program: program.to_owned(),
            args: args.iter().map(|a| (*a).to_owned()).collect(),
            envs: envs
                .iter()
                .map(|(k, v)| ((*k).to_owned(), (*v).to_owned()))
                .collect(),
        };
        Self {
            language: language.into(),
            mode,
            auxiliary_files: std::sync::Arc::default(),
            declared_auxiliary_files: Vec::new(),
            referenced_paths_unsupported: std::sync::atomic::AtomicBool::new(false),
            in_memory_parse_unsupported: std::sync::atomic::AtomicBool::new(false),
            config,
            state: Mutex::new(Supervised {
                pipe: None,
                generation: 0,
                started: false,
                crash_streak: 0,
            }),
            generation: AtomicU64::new(0),
            child_pid: AtomicU32::new(0),
            last_used_ms: AtomicU64::new(0),
            health: StdioHealth::new(),
            probe_timeout: DEFAULT_PROBE_TIMEOUT,
            rpc_timeout: parse_rpc_timeout(std::env::var(RPC_TIMEOUT_ENV).ok().as_deref()),
        }
    }

    /// Reap an idle child using the same EOF grace period as normal shutdown. A busy slot
    /// is skipped. The next caller waits for reaping to finish before it can start a child.
    pub fn reap_idle(&self, ttl: Duration) -> bool {
        if ttl.is_zero() {
            return false;
        }
        let Ok(mut state) = self.state.try_lock() else {
            return false;
        };
        if state
            .pipe
            .as_ref()
            .is_none_or(|pipe| pipe.last_used.elapsed() < ttl)
        {
            return false;
        }
        drop(state.pipe.take());
        self.child_pid.store(0, Ordering::Release);
        self.health.set(StdioHealthState::Sleeping);
        true
    }

    /// Supply known inputs for a standard sidecar before its first RPC. Other slots for
    /// the same command can reuse the first slot's negotiated input list.
    #[must_use]
    pub fn with_auxiliary_discovery(mut self, declared: &[&str], first: Option<&Self>) -> Self {
        self.declared_auxiliary_files = declared.iter().map(ToString::to_string).collect();
        if let Some(first) = first {
            self.auxiliary_files = first.auxiliary_files.clone();
        }
        self
    }

    /// Bound the startup `validation_auxiliary_files` probe by `timeout` instead of
    /// [`DEFAULT_PROBE_TIMEOUT`] (issue #167): a sidecar that does not answer in time is killed
    /// and reaped, and the probe fails open to no auxiliary files.
    pub fn with_probe_timeout(mut self, timeout: Duration) -> Self {
        self.probe_timeout = timeout;
        self
    }

    /// Bound every non-probe RPC by `timeout` (`None` = unbounded) instead of the
    /// [`RPC_TIMEOUT_ENV`] / [`DEFAULT_RPC_TIMEOUT`] bound (#281).
    #[must_use]
    pub fn with_rpc_timeout(mut self, timeout: Option<Duration>) -> Self {
        self.rpc_timeout = timeout;
        self
    }

    /// Supervisor generation of the slot: `0` for the first child, `+1` per respawn. Never
    /// decreases; readable (lock-free) while a call is in flight.
    pub fn generation(&self) -> u64 {
        self.generation.load(Ordering::Acquire)
    }

    /// Pid of the live child, `None` while the slot is dead (between a crash and its respawn).
    pub fn child_pid(&self) -> Option<u32> {
        let pid = self.child_pid.load(Ordering::Acquire);
        (pid != 0).then_some(pid)
    }

    /// Last use in process-local monotonic milliseconds, without taking the slot lock.
    pub fn last_used_ms(&self) -> Option<u64> {
        self.last_used_ms.load(Ordering::Acquire).checked_sub(1)
    }

    fn record_use(&self) {
        static START: std::sync::OnceLock<std::time::Instant> = std::sync::OnceLock::new();
        let elapsed = START.get_or_init(ProcessPipe::now).elapsed().as_millis();
        let millis = u64::try_from(elapsed).unwrap_or(u64::MAX);
        self.last_used_ms
            .store(millis.saturating_add(1), Ordering::Release);
    }

    /// Health observed by the supervisor, without running a probe.
    pub fn health(&self) -> StdioHealth {
        self.health.clone()
    }

    /// Lock the supervisor. A panic while the lock was held may have left a half-read reply on
    /// the pipe, so a poisoned lock retires its child (the next call respawns) instead of
    /// wedging the slot forever.
    fn lock_state(&self) -> MutexGuard<'_, Supervised> {
        match self.state.lock() {
            Ok(guard) => guard,
            Err(poisoned) => {
                let mut guard = poisoned.into_inner();
                self.health.set(StdioHealthState::Unavailable);
                drop(guard.pipe.take());
                self.child_pid.store(0, Ordering::Release);
                self.state.clear_poison();
                guard
            }
        }
    }

    /// Reap the current child (if any) and spawn a fresh one at `generation + 1`, after the
    /// bounded backoff of the current crash streak. On failure the slot stays dead and the NEXT
    /// call tries again (no permanent wedge).
    fn respawn(&self, st: &mut Supervised) -> Result<(), String> {
        self.health.set(StdioHealthState::Respawning);
        // `ProcessPipe::drop` closes stdin, waits briefly, then kills and reaps the child.
        drop(st.pipe.take());
        self.child_pid.store(0, Ordering::Release);
        st.crash_streak = st.crash_streak.saturating_add(1);
        let mut last_error = String::new();
        for attempt in 0..RESPAWN_ATTEMPTS {
            let delay = respawn_backoff(st.crash_streak.saturating_sub(1).saturating_add(attempt));
            if !delay.is_zero() {
                std::thread::sleep(delay);
            }
            let generation = st.generation.saturating_add(u64::from(st.started));
            match self.config.spawn_child(generation) {
                Ok(pipe) => {
                    self.child_pid.store(pipe.child.id(), Ordering::Release);
                    st.pipe = Some(pipe);
                    st.generation = generation;
                    st.started = true;
                    self.generation.store(generation, Ordering::Release);
                    self.record_use();
                    self.health.set(StdioHealthState::Healthy);
                    return Ok(());
                }
                Err(e) => last_error = e,
            }
        }
        self.health.set(StdioHealthState::Unavailable);
        Err(last_error)
    }

    /// One JSON-RPC round trip on the CURRENT generation's pipe. `params` is serialized straight
    /// into the request line (never through an intermediate `serde_json::Value` tree, which
    /// re-allocated every body of a multi-megabyte snapshot) and written with a single
    /// `write_all`. Any failure after bytes may have reached the pipe is [`CallError::Crashed`]:
    /// the pipe can no longer be trusted to answer the NEXT request with its own reply. With a
    /// `deadline`, a missing reply is [`CallError::TimedOut`] instead of blocking forever.
    fn round_trip<P: Serialize>(
        st: &mut Supervised,
        method: &str,
        params: &P,
        deadline: Option<Duration>,
    ) -> Result<Value, CallError> {
        let current = st.generation;
        let pipe = st
            .pipe
            .as_mut()
            .ok_or_else(|| CallError::Crashed("adapter has no live child".into()))?;
        if pipe.generation != current {
            // Generation fence: never read a reply off a retired generation's pipe.
            return Err(CallError::Crashed(format!(
                "stale adapter generation {} (current {current})",
                pipe.generation
            )));
        }
        let id = pipe.next_id;
        pipe.next_id = pipe.next_id.wrapping_add(1);

        let req = RpcRequest { id, method, params };
        let mut line = serde_json::to_vec(&req).map_err(|e| CallError::Adapter(e.to_string()))?;
        line.push(b'\n');
        let stdin = pipe
            .stdin
            .as_mut()
            .ok_or_else(|| CallError::Crashed("adapter stdin is closed".into()))?;
        stdin
            .write_all(&line)
            .map_err(|e| CallError::Crashed(format!("adapter write error: {e}")))?;
        stdin
            .flush()
            .map_err(|e| CallError::Crashed(format!("adapter flush error: {e}")))?;

        let received = match deadline {
            None => pipe
                .replies
                .recv()
                .map_err(|_| RecvTimeoutError::Disconnected),
            Some(limit) => pipe.replies.recv_timeout(limit),
        };
        let resp_line = match received {
            Ok(Ok(line)) => line,
            Ok(Err(e)) => return Err(CallError::Crashed(format!("adapter read error: {e}"))),
            Err(RecvTimeoutError::Disconnected) => {
                return Err(CallError::Crashed(format!(
                    "adapter EOF while calling `{method}`"
                )));
            }
            Err(RecvTimeoutError::Timeout) => {
                return Err(CallError::TimedOut(format!(
                    "no reply to `{method}` within {:?}",
                    deadline.unwrap_or_default()
                )));
            }
        };

        let resp: RpcResponse = serde_json::from_str(&resp_line).map_err(|e| {
            CallError::Crashed(format!(
                "invalid adapter JSON response: {e}; raw={resp_line}"
            ))
        })?;
        if !resp.ok {
            return Err(CallError::Adapter(
                resp.error.unwrap_or_else(|| "unknown adapter error".into()),
            ));
        }
        Ok(resp.result.unwrap_or(Value::Null))
    }

    /// Supervised call: respawn a dead slot first, run the round trip, and on a crash reap the
    /// child and respawn it at `generation + 1`. [`retry_safe`] methods are then retried ONCE on
    /// the fresh generation; everything else (notably `validate_scoped`) reports the crash so
    /// the caller fails closed, while the slot is already healthy for the next request.
    fn call<P: Serialize>(&self, method: &str, params: P) -> Result<Value, String> {
        self.supervised_call(method, &params, None)
            .map_err(CallError::into_message)
    }

    /// [`Self::call`] with every round trip bounded by `timeout` (issue #167). A sidecar that does
    /// not answer in time is killed and reaped (see [`Self::retire_stalled`]) and the call fails
    /// with [`CallError::TimedOut`] WITHOUT a retry, so a stalled worker costs one `timeout`.
    fn call_with_timeout<P: Serialize>(
        &self,
        method: &str,
        params: &P,
        timeout: Duration,
    ) -> Result<Value, CallError> {
        self.supervised_call(method, params, Some(timeout))
    }

    /// The supervision loop behind [`Self::call`] / [`Self::call_with_timeout`].
    fn supervised_call<P: Serialize>(
        &self,
        method: &str,
        params: &P,
        deadline: Option<Duration>,
    ) -> Result<Value, CallError> {
        // Probes pass their own (shorter) deadline; everything else is bounded too (#281).
        let deadline = deadline.or(self.rpc_timeout);
        let max_retries = u32::from(retry_safe(method));
        let mut st = self.lock_state();
        let mut attempts_left = max_retries;
        loop {
            if st.pipe.is_none() {
                self.respawn(&mut st).map_err(|e| {
                    CallError::Crashed(format!(
                        "adapter `{}` is down (generation {}) and could not be respawned: {e}",
                        self.language, st.generation
                    ))
                })?;
            }
            let reply = Self::round_trip(&mut st, method, params, deadline);
            if let Some(pipe) = &mut st.pipe {
                pipe.last_used = ProcessPipe::now();
                self.record_use();
            }
            match reply {
                Ok(val) => {
                    st.crash_streak = 0;
                    return Ok(val);
                }
                Err(CallError::Adapter(msg)) => {
                    st.crash_streak = 0;
                    return Err(CallError::Adapter(msg));
                }
                Err(CallError::TimedOut(cause)) => {
                    let dead = st.generation;
                    self.retire_stalled(&mut st);
                    return Err(CallError::TimedOut(format!(
                        "adapter `{}` worker timed out during `{method}` (generation {dead}): {cause}; worker killed and reaped",
                        self.language
                    )));
                }
                Err(CallError::Crashed(cause)) => {
                    let dead = st.generation;
                    let recovered = self.respawn(&mut st);
                    if recovered.is_ok() && attempts_left > 0 {
                        attempts_left -= 1;
                        continue;
                    }
                    let note = match recovered {
                        Ok(()) => format!("respawned as generation {}", st.generation),
                        Err(e) => format!("respawn failed: {e}"),
                    };
                    return Err(CallError::Crashed(format!(
                        "adapter `{}` worker crashed during `{method}` (generation {dead}): {cause}; {note}",
                        self.language
                    )));
                }
            }
        }
    }

    /// Kill and reap a child that missed its deadline (no EOF grace period: it is stalled) and
    /// leave the slot dead and `Unavailable`, so it never wedges or leaks a child. The NEXT call
    /// respawns it; a stalled probe itself is never retried.
    fn retire_stalled(&self, st: &mut Supervised) {
        self.health.set(StdioHealthState::Unavailable);
        if let Some(mut pipe) = st.pipe.take() {
            let _ = pipe.child.kill();
            // `ProcessPipe::drop` reaps the child and joins (or detaches) its stdout reader.
            drop(pipe);
        }
        self.child_pid.store(0, Ordering::Release);
    }

    /// Extract a minimal self-contained sub-snapshot covering `seed_containers` plus their
    /// transitive dependency closure (`refs` + `dep_order`). Avoids serializing 10k+ unrelated
    /// containers over stdio JSON-RPC on large monorepos!
    ///
    /// Borrowed (zero-copy) when nothing would be dropped: small snapshots, and the common case
    /// of a snapshot that already IS a closure slice (the engine hands adapters
    /// `ObjectStore::get_closure_snapshot` slices), so its bodies are never deep-cloned.
    fn slice_closure<'a>(
        snapshot: &'a Snapshot,
        seed_containers: &BTreeSet<ContainerId>,
    ) -> std::borrow::Cow<'a, Snapshot> {
        if snapshot.containers.len() <= 64 {
            return std::borrow::Cow::Borrowed(snapshot);
        }
        let mut wanted_ctrs: BTreeSet<ContainerId> = seed_containers.clone();
        let mut frontier: Vec<ContainerId> = seed_containers.iter().cloned().collect();

        while let Some(cid) = frontier.pop() {
            if let Some(ctr) = snapshot.containers.get(&cid) {
                for dep in &ctr.dep_order {
                    if wanted_ctrs.insert(dep.container_id.clone()) {
                        frontier.push(dep.container_id.clone());
                    }
                }
                for sid in &ctr.members {
                    if let Some(sv) = snapshot.symbols.get(sid) {
                        for edge in &sv.refs {
                            if let Some(target) = snapshot.symbols.get(&edge.to)
                                && wanted_ctrs.insert(target.container_id.clone())
                            {
                                frontier.push(target.container_id.clone());
                            }
                        }
                    }
                }
            }
        }

        if snapshot.containers.keys().all(|c| wanted_ctrs.contains(c))
            && snapshot
                .symbols
                .values()
                .all(|sv| wanted_ctrs.contains(&sv.container_id))
        {
            return std::borrow::Cow::Borrowed(snapshot);
        }

        let mut containers = BTreeMap::new();
        let mut symbols = BTreeMap::new();
        for cid in &wanted_ctrs {
            if let Some(ctr) = snapshot.containers.get(cid) {
                containers.insert(cid.clone(), ctr.clone());
                for sid in &ctr.members {
                    if let Some(sv) = snapshot.symbols.get(sid) {
                        symbols.insert(sid.clone(), sv.clone());
                    }
                }
            }
        }
        // Also include any live symbols belonging to wanted_ctrs that were newly staged into a container
        for (sid, sv) in &snapshot.symbols {
            if wanted_ctrs.contains(&sv.container_id) {
                symbols.entry(sid.clone()).or_insert_with(|| sv.clone());
            }
        }

        std::borrow::Cow::Owned(Snapshot {
            snapshot_id: snapshot.snapshot_id.clone(),
            symbols,
            containers,
        })
    }

    /// Closure seeds of a validation call: the containers of `to_check`; every container drifted
    /// from the on-disk import checkout (`sym_ver > 0`, or a newly created empty container),
    /// which `CommitEngine` already seeded via `disk_drift_seeds`; declared auxiliary files; and
    /// every container of ANOTHER language: build inputs and the compile-time inputs (e.g.
    /// `include_str!` targets) the router materialized from `validation_referenced_paths`.
    ///
    /// Without them, re-slicing a >64-container snapshot would drop files that have no symbol
    /// edge from `to_check`, and the sidecar would compile committed code against stale or
    /// missing on-disk copies.
    fn validation_seeds(
        &self,
        overlay_snapshot: &Snapshot,
        to_check: &BTreeSet<SymbolId>,
    ) -> BTreeSet<ContainerId> {
        let mut seeds: BTreeSet<ContainerId> = to_check
            .iter()
            .filter_map(|sid| overlay_snapshot.symbols.get(sid))
            .map(|sv| sv.container_id.clone())
            .collect();
        for sv in overlay_snapshot.symbols.values() {
            if sv.sym_ver > 0 {
                seeds.insert(sv.container_id.clone());
            }
        }
        let auxiliary = self.auxiliary_files.get().map_or(&[][..], Vec::as_slice);
        for (cid, ctr) in &overlay_snapshot.containers {
            if ctr.members.is_empty()
                || ctr.language != self.language
                || sace_engine::adapter::matches_validation_auxiliary_file(
                    &ctr.path_meta,
                    auxiliary,
                )
            {
                seeds.insert(cid.clone());
            }
        }
        seeds
    }

    /// Minimal slice for projecting one container: only that container + 1-hop referenced symbols/containers.
    fn slice_for_project(snapshot: &Snapshot, container_id: &ContainerId) -> Snapshot {
        if snapshot.containers.len() <= 64 {
            return snapshot.clone();
        }
        let mut containers = BTreeMap::new();
        let mut symbols = BTreeMap::new();
        if let Some(ctr) = snapshot.containers.get(container_id) {
            containers.insert(container_id.clone(), ctr.clone());
            for dep in &ctr.dep_order {
                if let Some(dctr) = snapshot.containers.get(&dep.container_id) {
                    containers.insert(dep.container_id.clone(), dctr.clone());
                }
            }
        }
        for (sid, sv) in &snapshot.symbols {
            if &sv.container_id == container_id {
                symbols.insert(sid.clone(), sv.clone());
                for edge in &sv.refs {
                    if let Some(target) = snapshot.symbols.get(&edge.to) {
                        symbols.insert(target.symbol_id.clone(), target.clone());
                        if let Some(tctr) = snapshot.containers.get(&target.container_id) {
                            containers.insert(target.container_id.clone(), tctr.clone());
                        }
                    }
                }
            }
        }
        Snapshot {
            snapshot_id: snapshot.snapshot_id.clone(),
            symbols,
            containers,
        }
    }

    /// Call any sidecar JSON-RPC method directly (methods outside the [`LanguageAdapter`] trait,
    /// e.g. `rename_symbol_body`). Returns the raw `result` value. Supervised like every call,
    /// but never retried unless the method is a known pure one.
    pub fn call_raw(&self, method: &str, params: Value) -> Result<Value, String> {
        self.call(method, params)
    }

    /// Language-aware rename of `old_name` -> `new_name` inside one symbol body (or import line)
    /// via the sidecar's `rename_symbol_body` RPC: only genuine identifier tokens change (never
    /// strings, comments or longer identifiers). Returns `(rewritten body, replacement count)`.
    pub fn rename_symbol_body(
        &self,
        body: &str,
        old_name: &str,
        new_name: &str,
        is_definition: bool,
    ) -> Result<(String, u64), String> {
        let val = self.call(
            "rename_symbol_body",
            json!({
                "body": body,
                "old_name": old_name,
                "new_name": new_name,
                "is_definition": is_definition,
            }),
        )?;
        let new_body = val
            .get("body")
            .and_then(Value::as_str)
            .ok_or_else(|| {
                format!(
                    "adapter `{}` returned an invalid rename_symbol_body reply: {val}",
                    self.language
                )
            })?
            .to_string();
        let replacements = val.get("replacements").and_then(Value::as_u64).unwrap_or(0);
        Ok((new_body, replacements))
    }

    /// The source conventions of `symbol`'s language, else of this sidecar's language
    /// ([`conventions::for_language`]).
    fn conventions_for(&self, symbol: &SymbolVersion) -> &'static conventions::Conventions {
        let own = conventions::for_language(&symbol.language);
        if *own == conventions::LEGACY {
            conventions::for_language(&self.language)
        } else {
            own
        }
    }

    /// One-time import of an existing repository on disk into a SACE `Snapshot`.
    pub fn import_repo(&self, repo_root: &str) -> Result<Snapshot, String> {
        let val = self.call("import_repo", json!({ "repo_root": repo_root }))?;
        serde_json::from_value(val).map_err(|e| format!("failed to decode imported snapshot: {e}"))
    }
}

impl LanguageAdapter for StdioAdapter {
    fn language(&self) -> &str {
        &self.language
    }

    fn soundness_mode(&self) -> SoundnessMode {
        self.mode
    }

    fn compute_derived_writes(
        &self,
        snapshot: &Snapshot,
        writes: &BTreeMap<SymbolId, SymbolVersion>,
    ) -> BTreeMap<SymbolId, SymbolVersion> {
        let seeds: BTreeSet<ContainerId> =
            writes.values().map(|sv| sv.container_id.clone()).collect();
        let sliced = Self::slice_closure(snapshot, &seeds);
        let Ok(val) = self.call(
            "compute_derived_writes",
            SnapshotParams {
                snapshot: &sliced,
                rest: json!({ "writes": writes }),
            },
        ) else {
            return BTreeMap::new();
        };
        val.get("derived_writes")
            .and_then(|v| serde_json::from_value(v.clone()).ok())
            .unwrap_or_default()
    }

    fn classify_compat(&self, old: &Contract, new: &Contract) -> CompatClass {
        let Ok(val) = self.call("classify_compat", json!({ "old": old, "new": new })) else {
            return CompatClass::Unknown;
        };
        val.get("compat")
            .and_then(|v| serde_json::from_value(v.clone()).ok())
            .unwrap_or(CompatClass::Unknown)
    }

    fn impacted(&self, snapshot: &Snapshot, target: &SymbolId) -> BTreeSet<SymbolId> {
        if snapshot.containers.len() > 64 {
            // Fast O(N) local scan for direct reverse-refs & structural children, avoiding
            // multi-megabyte JSON serialization on huge monorepos.
            let mut out = BTreeSet::new();
            for sv in snapshot.symbols.values() {
                if !sv.alive {
                    continue;
                }
                if sv
                    .refs
                    .iter()
                    .any(|e| &e.to == target && e.kind != sace_model::EdgeKind::Unresolved)
                    || sv.parent_id.as_ref() == Some(target)
                {
                    out.insert(sv.symbol_id.clone());
                }
            }
            return out;
        }
        let Ok(val) = self.call(
            "impacted",
            SnapshotParams {
                snapshot,
                rest: json!({ "target": target }),
            },
        ) else {
            return BTreeSet::new();
        };
        val.get("impacted")
            .and_then(|v| serde_json::from_value(v.clone()).ok())
            .unwrap_or_default()
    }

    fn known_validation_auxiliary_files(&self) -> Vec<String> {
        self.auxiliary_files
            .get()
            .unwrap_or(&self.declared_auxiliary_files)
            .clone()
    }

    fn validation_auxiliary_files(&self) -> Vec<String> {
        self.auxiliary_files
            .get_or_init(|| {
                // A stalled sidecar cannot hold up validation-input discovery indefinitely.
                // Keep the declared inputs if discovery is unavailable.
                match self.call_with_timeout(
                    "validation_auxiliary_files",
                    &json!({}),
                    self.probe_timeout,
                ) {
                    Ok(value) => serde_json::from_value(value)
                        .unwrap_or_else(|_| self.declared_auxiliary_files.clone()),
                    // Adapters without the probe answer `ok: false`: expected, stay silent.
                    Err(CallError::Adapter(_)) => self.declared_auxiliary_files.clone(),
                    Err(e) => {
                        eprintln!(
                            "sace-adapter-stdio: `{}` validation_auxiliary_files probe failed, using declared inputs: {}",
                            self.language,
                            e.into_message()
                        );
                        self.declared_auxiliary_files.clone()
                    }
                }
            })
            .clone()
    }

    fn validate_scoped(
        &self,
        overlay_snapshot: &Snapshot,
        to_check: &BTreeSet<SymbolId>,
    ) -> Result<(), Vec<Diagnostic>> {
        self.validate_scoped_with_hints(
            overlay_snapshot,
            to_check,
            sace_engine::ValidationHints::default(),
        )
    }

    fn validate_scoped_with_hints(
        &self,
        overlay_snapshot: &Snapshot,
        to_check: &BTreeSet<SymbolId>,
        hints: sace_engine::ValidationHints,
    ) -> Result<(), Vec<Diagnostic>> {
        let seeds = self.validation_seeds(overlay_snapshot, to_check);
        let sliced = Self::slice_closure(overlay_snapshot, &seeds);
        let to_check_vec: Vec<&String> = to_check.iter().collect();
        let mut rest = json!({ "to_check": to_check_vec });
        if let Value::Object(fields) = &mut rest {
            if hints.direct_packages_only {
                fields.insert("direct_packages_only".into(), Value::Bool(true));
            }
            if hints.advisory {
                fields.insert("advisory".into(), Value::Bool(true));
            }
        }
        match self.call(
            "validate_scoped",
            SnapshotParams {
                snapshot: &sliced,
                rest,
            },
        ) {
            Ok(val) => {
                let diags: Vec<Diagnostic> = val
                    .get("diagnostics")
                    .and_then(|v| serde_json::from_value(v.clone()).ok())
                    .unwrap_or_default();
                if diags.is_empty() { Ok(()) } else { Err(diags) }
            }
            // Fail closed: an adapter error, a crashed / OOM-killed worker or a broken pipe is
            // NEVER read as "no diagnostics". The supervisor has already respawned the slot at
            // `generation + 1`, so a retried commit runs on a fresh, clean worker.
            Err(msg) => Err(vec![Diagnostic {
                symbol_id: "__adapter__".into(),
                line: 1,
                message: format!("validate_scoped failed closed: {msg}"),
                suggestion: Some("retry: the adapter worker was restarted".into()),
            }]),
        }
    }

    /// `validation_referenced_paths {snapshot, to_check}` -> `{paths}`, over the same closure
    /// slice `validate_scoped` sends. A sidecar without the method (`ok: false`, e.g. `ts` /
    /// `py` / `php` / `quint`) is remembered and never asked again; a crashed or garbled worker
    /// fails open to no paths (the validator then reads its checkout and fails closed when a
    /// referenced file is missing there).
    fn validation_referenced_paths(
        &self,
        snapshot: &Snapshot,
        to_check: &BTreeSet<SymbolId>,
    ) -> BTreeSet<String> {
        if self.referenced_paths_unsupported.load(Ordering::Acquire) {
            return BTreeSet::new();
        }
        let seeds = self.validation_seeds(snapshot, to_check);
        let sliced = Self::slice_closure(snapshot, &seeds);
        let to_check_vec: Vec<&String> = to_check.iter().collect();
        let params = SnapshotParams {
            snapshot: &sliced,
            rest: json!({ "to_check": to_check_vec }),
        };
        match self.supervised_call("validation_referenced_paths", &params, None) {
            Ok(val) => val
                .get("paths")
                .and_then(|v| serde_json::from_value(v.clone()).ok())
                .unwrap_or_default(),
            Err(CallError::Adapter(_)) => {
                self.referenced_paths_unsupported
                    .store(true, Ordering::Release);
                BTreeSet::new()
            }
            Err(e) => {
                eprintln!(
                    "sace-adapter-stdio: `{}` validation_referenced_paths failed open (no referenced paths): {}",
                    self.language,
                    e.into_message()
                );
                BTreeSet::new()
            }
        }
    }

    fn project_container(
        &self,
        snapshot: &Snapshot,
        container_id: &ContainerId,
    ) -> Result<ProjectedContainer, String> {
        let sliced = Self::slice_for_project(snapshot, container_id);
        let val = self.call(
            "project_container",
            SnapshotParams {
                snapshot: &sliced,
                rest: json!({ "container_id": container_id }),
            },
        )?;
        serde_json::from_value(val).map_err(|e| format!("failed to decode projection: {e}"))
    }

    fn analyze_symbol(
        &self,
        overlay_snapshot: &Snapshot,
        symbol: &SymbolVersion,
    ) -> Result<(BTreeSet<DependencyEdge>, Contract), String> {
        self.analyze_symbol_with_doc(overlay_snapshot, symbol)
            .map(|a| (a.refs, a.contract))
    }

    fn analyze_symbol_with_doc(
        &self,
        overlay_snapshot: &Snapshot,
        symbol: &SymbolVersion,
    ) -> Result<SymbolAnalysis, String> {
        #[derive(Deserialize)]
        struct Analysis {
            refs: Vec<DependencyEdge>,
            contract: Contract,
            /// Optional: adapters that do not report docs omit it (stored doc kept).
            #[serde(default)]
            doc: Option<String>,
        }
        let mut seeds = BTreeSet::new();
        seeds.insert(symbol.container_id.clone());
        let mut sliced = Self::slice_closure(overlay_snapshot, &seeds);
        // The engine's probe overlay already carries `symbol`: only copy when it does not.
        if sliced.symbols.get(&symbol.symbol_id) != Some(symbol) {
            sliced
                .to_mut()
                .symbols
                .insert(symbol.symbol_id.clone(), symbol.clone());
        }
        let val = self.call(
            "analyze_symbol",
            SnapshotParams {
                snapshot: &sliced,
                rest: json!({ "symbol_id": symbol.symbol_id }),
            },
        )?;
        // Fail closed: a reply without both fields must never be read as "no edges".
        let a: Analysis = serde_json::from_value(val).map_err(|e| {
            format!(
                "adapter `{}` returned an invalid analyze_symbol reply: {e}",
                self.language
            )
        })?;
        // Re-hash on our side so the contract hash always matches `Contract::new`.
        let contract = Contract::new(a.contract.language, a.contract.surface);
        Ok(SymbolAnalysis {
            refs: a.refs.into_iter().collect(),
            contract,
            doc: a.doc,
        })
    }

    fn parse_symbol(&self, body: &str) -> Result<ParsedSymbol, String> {
        let val = self.call("parse_symbol", json!({ "body": body }))?;
        let mut parsed: ParsedSymbol = serde_json::from_value(val).map_err(|e| {
            format!(
                "adapter `{}` returned an invalid parse_symbol reply: {e}",
                self.language
            )
        })?;
        // Re-hash on our side so the contract hash always matches `Contract::new`.
        parsed.contract = parsed
            .contract
            .map(|c| Contract::new(c.language, c.surface));
        Ok(parsed)
    }

    fn import_repo(&self, repo_root: &str) -> Result<Snapshot, String> {
        Self::import_repo(self, repo_root)
    }

    fn import_files(&self, repo_root: &str, rel_paths: &[String]) -> Result<Snapshot, String> {
        let val = self.call(
            "import_files",
            json!({ "repo_root": repo_root, "files": rel_paths }),
        )?;
        serde_json::from_value(val).map_err(|e| format!("failed to decode imported files: {e}"))
    }

    /// The optional `parse_in_memory` method (`{ "path", "content" }` -> the partial snapshot
    /// `import_files` yields for a checkout holding only that file), so `write_file` never
    /// materializes a scratch checkout for a sidecar that parses in memory (`adapters/rs`, #279).
    ///
    /// A sidecar without the method (it answers `unknown method` / `method not found` /
    /// JSON-RPC `-32601`) is remembered and never asked again. Every miss, including a crash or
    /// an undecodable reply, is [`InMemoryParseError::RequiresDisk`]: the in-memory parse is only
    /// a fast path, and the scratch-root `import_files` stays authoritative (it reports the
    /// importer's own error), so no sidecar can make a write fail that the disk import accepts.
    fn parse_in_memory(&self, path: &str, content: &str) -> Result<Snapshot, InMemoryParseError> {
        if self.in_memory_parse_unsupported.load(Ordering::Acquire) {
            return Err(InMemoryParseError::RequiresDisk);
        }
        let params = json!({ "path": path, "content": content });
        let failure = match self.supervised_call("parse_in_memory", &params, None) {
            Ok(val) => match serde_json::from_value(val) {
                Ok(snapshot) => return Ok(snapshot),
                Err(e) => format!("undecodable snapshot: {e}"),
            },
            Err(CallError::Adapter(message)) if is_unknown_method(&message) => {
                self.in_memory_parse_unsupported
                    .store(true, Ordering::Release);
                return Err(InMemoryParseError::RequiresDisk);
            }
            Err(e) => e.into_message(),
        };
        eprintln!(
            "sace-adapter-stdio: `{}` parse_in_memory of `{path}` fell back to a scratch-root import: {failure}",
            self.language
        );
        Err(InMemoryParseError::RequiresDisk)
    }

    fn is_public(&self, symbol: &SymbolVersion) -> bool {
        self.conventions_for(symbol).is_public(symbol)
    }

    fn is_test(&self, symbol: &SymbolVersion) -> bool {
        self.conventions_for(symbol).is_test(symbol)
    }

    fn skipped_test_markers(&self, symbol: &SymbolVersion) -> usize {
        self.conventions_for(symbol).skipped_test_markers(symbol)
    }

    fn test_probe_markers(&self) -> Vec<String> {
        conventions::for_language(&self.language).test_probe_markers()
    }

    fn rename_symbol_body(
        &self,
        _language: &str,
        body: &str,
        old_name: &str,
        new_name: &str,
        is_definition: bool,
    ) -> Result<(String, usize), String> {
        let (rewritten, count) =
            Self::rename_symbol_body(self, body, old_name, new_name, is_definition)?;
        Ok((rewritten, usize::try_from(count).unwrap_or(usize::MAX)))
    }

    /// `plan_move_containers {snapshot, moves}`. The WHOLE snapshot is sent (never a closure
    /// slice): callers of a moved container are reverse dependencies anywhere in the repo.
    fn plan_move_containers(
        &self,
        snapshot: &Snapshot,
        moves: &[ContainerMoveRequest],
    ) -> Result<MovePlan, String> {
        let val = self.call(
            "plan_move_containers",
            SnapshotParams {
                snapshot,
                rest: json!({ "moves": moves }),
            },
        )?;
        serde_json::from_value(val).map_err(|e| {
            format!(
                "invalid plan_move_containers reply from `{}`: {e}",
                self.language
            )
        })
    }
}

/// `{ "snapshot": .., <rest> }` RPC params, serialized by reference: the (possibly
/// multi-megabyte) snapshot is written straight to the pipe, never cloned into a `Value`.
#[derive(Serialize)]
struct SnapshotParams<'a> {
    snapshot: &'a Snapshot,
    #[serde(flatten)]
    rest: Value,
}

/// Issue #167: the startup `validation_auxiliary_files` probe is bounded. Hostile scripted `sh`
/// sidecars prove a stalled (or crashed) adapter fails the probe open promptly and is killed and
/// reaped, instead of wedging repository startup in an unbounded `read_line`.
#[cfg(test)]
#[cfg(unix)]
mod tests {
    use super::{
        Duration, InMemoryParseError, LanguageAdapter, SoundnessMode, StdioAdapter,
        StdioHealthState,
    };
    use sace_model::{Container, Contract, Snapshot, SymbolVersion};
    use serde_json::{Value, json};
    use std::collections::BTreeSet;

    /// One single-symbol file `ctr_{i}` / `sym_{i}` (never drifted: `sym_ver = 0`).
    fn file(snap: &mut Snapshot, i: usize, path: &str, language: &str) {
        let (cid, sid) = (format!("ctr_{i}"), format!("sym_{i}"));
        let mut container = Container::new(cid.clone(), language, "module", path, false);
        container.members = vec![sid.clone()];
        snap.containers.insert(cid.clone(), container);
        let mut sv = SymbolVersion {
            symbol_id: sid.clone(),
            alive: true,
            language: language.into(),
            kind: "function".into(),
            display_name: sid.clone(),
            namespace: "value".into(),
            container_id: cid,
            parent_id: None,
            visibility: "pub".into(),
            body: "x\n".into(),
            doc: String::new(),
            contract: Contract::new(language, ""),
            refs: BTreeSet::new(),
            order_rank: 0,
            body_hash: String::new(),
            version_hash: String::new(),
            body_commit: String::new(),
            meta_commit: String::new(),
            last_commit: String::new(),
            sym_ver: 0,
            source_line: None,
        };
        sv.rehash();
        snap.symbols.insert(sid, sv);
    }

    #[test]
    fn validation_slices_keep_every_container_of_another_language() {
        let adapter = sidecar("exec sleep 60");
        let mut snap = Snapshot::default();
        for i in 0..70 {
            file(&mut snap, i, &format!("src/m{i}.rs"), "rust");
        }
        file(&mut snap, 70, "assets/banner.txt", "text");
        let to_check = BTreeSet::from(["sym_0".to_string()]);
        let seeds = adapter.validation_seeds(&snap, &to_check);
        let sliced = StdioAdapter::slice_closure(&snap, &seeds);
        assert!(
            sliced.containers.contains_key("ctr_70") && sliced.symbols.contains_key("sym_70"),
            "a projected compile-time input must survive the closure slice"
        );
        assert!(
            !sliced.containers.contains_key("ctr_1"),
            "unrelated Rust files are still sliced away"
        );
    }

    #[test]
    fn referenced_paths_are_read_from_the_sidecar_reply() {
        let adapter = sidecar(
            r#"while IFS= read -r line; do printf '%s\n' '{"id":1,"ok":true,"result":{"paths":["assets/a.txt"]}}'; done"#,
        );
        let paths = adapter.validation_referenced_paths(&Snapshot::default(), &BTreeSet::new());
        assert_eq!(paths, BTreeSet::from(["assets/a.txt".to_string()]));
    }

    #[test]
    fn a_sidecar_without_referenced_paths_is_asked_only_once() {
        let log = std::env::temp_dir().join(format!(
            "sace-stdio-referenced-paths-{}.log",
            std::process::id()
        ));
        let _ = std::fs::remove_file(&log);
        let script = format!(
            r#"while IFS= read -r line; do echo x >> '{}'; printf '%s\n' '{{"id":1,"ok":false,"error":"unknown method: validation_referenced_paths"}}'; done"#,
            log.display()
        );
        let adapter = sidecar(&script);
        let pid = adapter.child_pid().expect("a live child");
        for _ in 0..3 {
            assert!(
                adapter
                    .validation_referenced_paths(&Snapshot::default(), &BTreeSet::new())
                    .is_empty()
            );
        }
        let calls = std::fs::read_to_string(&log)
            .unwrap_or_default()
            .lines()
            .count();
        let _ = std::fs::remove_file(&log);
        assert_eq!(
            calls, 1,
            "an unsupported method is cached after one round trip"
        );
        assert_eq!(
            adapter.child_pid(),
            Some(pid),
            "`ok: false` keeps the worker"
        );
    }

    /// A sidecar that logs every request line to a fresh log file and answers each with `reply`.
    fn logging_sidecar(tag: &str, reply: &str) -> (StdioAdapter, std::path::PathBuf) {
        let log = std::env::temp_dir().join(format!(
            "sace-stdio-parse-in-memory-{tag}-{}.log",
            std::process::id()
        ));
        let _ = std::fs::remove_file(&log);
        let script = format!(
            r#"while IFS= read -r line; do printf '%s\n' "$line" >> '{}'; printf '%s\n' '{reply}'; done"#,
            log.display()
        );
        (sidecar(&script), log)
    }

    fn logged_requests(log: &std::path::Path) -> Vec<Value> {
        let lines = std::fs::read_to_string(log).unwrap_or_default();
        let _ = std::fs::remove_file(log);
        lines
            .lines()
            .map(|line| serde_json::from_str(line).expect("a JSON request line"))
            .collect()
    }

    #[test]
    fn parse_in_memory_is_answered_by_the_sidecar() {
        let snapshot = Snapshot {
            snapshot_id: "snap_in_memory".into(),
            ..Snapshot::default()
        };
        let reply = json!({ "id": 1, "ok": true, "result": snapshot }).to_string();
        let (adapter, log) = logging_sidecar("ok", &reply);
        assert_eq!(
            adapter.parse_in_memory("src/lib.rs", "pub fn a() {}\n"),
            Ok(snapshot)
        );
        let requests = logged_requests(&log);
        assert_eq!(requests.len(), 1, "{requests:?}");
        assert_eq!(requests[0]["method"], json!("parse_in_memory"));
        assert_eq!(
            requests[0]["params"],
            json!({ "path": "src/lib.rs", "content": "pub fn a() {}\n" })
        );
    }

    #[test]
    fn a_sidecar_without_parse_in_memory_requires_disk_and_is_asked_only_once() {
        for (tag, error) in [
            ("unknown", "unknown method: parse_in_memory"),
            ("jsonrpc", "-32601 Method not found"),
        ] {
            let reply = json!({ "id": 1, "ok": false, "error": error }).to_string();
            let (adapter, log) = logging_sidecar(tag, &reply);
            let pid = adapter.child_pid();
            for _ in 0..3 {
                assert_eq!(
                    adapter.parse_in_memory("src/lib.rs", "pub fn a() {}\n"),
                    Err(InMemoryParseError::RequiresDisk),
                    "{error}"
                );
            }
            assert_eq!(logged_requests(&log).len(), 1, "{error}: cached");
            assert_eq!(adapter.child_pid(), pid, "`ok: false` keeps the worker");
        }
    }

    #[test]
    fn a_failed_in_memory_parse_falls_back_to_disk_without_caching() {
        let reply = json!({ "id": 1, "ok": false, "error": "parse exploded" }).to_string();
        let (adapter, log) = logging_sidecar("failed", &reply);
        for _ in 0..2 {
            assert_eq!(
                adapter.parse_in_memory("src/lib.rs", "pub fn a() {}\n"),
                Err(InMemoryParseError::RequiresDisk)
            );
        }
        assert_eq!(
            logged_requests(&log).len(),
            2,
            "a real failure is not mistaken for a missing method"
        );
    }

    /// Probe deadline of the hostile-sidecar tests (production default: 5 s).
    const PROBE_TIMEOUT: Duration = Duration::from_millis(150);

    /// A probe that must not hang finishes well within this bound.
    const PROMPT: Duration = Duration::from_secs(1);

    fn sidecar(script: &str) -> StdioAdapter {
        StdioAdapter::spawn("rust", SoundnessMode::StaticSound, "sh", &["-c", script])
            .expect("spawn the scripted sidecar")
            .with_probe_timeout(PROBE_TIMEOUT)
    }

    #[expect(
        clippy::disallowed_methods,
        reason = "the regression asserts a wall-clock bound on a probe that used to hang"
    )]
    fn timed<T>(f: impl FnOnce() -> T) -> (T, Duration) {
        let start = std::time::Instant::now();
        let out = f();
        (out, start.elapsed())
    }

    /// `kill -0 pid` succeeds while `pid` exists, including as an unreaped zombie.
    fn pid_exists(pid: u32) -> bool {
        sace_host::command("kill")
            .args(["-0", &pid.to_string()])
            .stderr(std::process::Stdio::null())
            .status()
            .is_ok_and(|status| status.success())
    }

    fn lazy_sidecar() -> StdioAdapter {
        StdioAdapter::lazy_with_env(
            "python",
            SoundnessMode::DynamicPartial,
            "sh",
            &[
                "-c",
                r#"while IFS= read -r line; do printf '{"id":1,"ok":true,"result":%s}\n' "$$"; done"#,
            ],
            &[],
        )
    }

    #[test]
    fn concurrent_calls_share_one_cold_child() {
        let adapter = lazy_sidecar();
        assert_eq!(adapter.health().status(), StdioHealthState::Sleeping);
        assert_eq!(adapter.child_pid(), None);
        assert_eq!(adapter.last_used_ms(), None);

        let ready = std::sync::Barrier::new(8);
        let replies = std::thread::scope(|scope| {
            let callers: Vec<_> = (0..8)
                .map(|_| {
                    scope.spawn(|| {
                        ready.wait();
                        adapter.call_raw("echo", json!({}))
                    })
                })
                .collect();
            callers
                .into_iter()
                .map(|caller| caller.join().unwrap().unwrap())
                .collect::<Vec<_>>()
        });
        let pid = adapter.child_pid().unwrap();
        assert!(replies.iter().all(|reply| reply == &json!(pid)));
        assert_eq!(adapter.generation(), 0);
        assert_eq!(adapter.health().status(), StdioHealthState::Healthy);
        assert!(adapter.last_used_ms().is_some());
    }

    #[test]
    fn idle_reap_skips_busy_slots_and_allows_the_next_call_to_restart() {
        let adapter = lazy_sidecar();
        let ttl = Duration::from_secs(1);
        assert!(!adapter.reap_idle(ttl));
        adapter.call_raw("echo", json!({})).unwrap();
        let old_pid = adapter.child_pid().unwrap();
        {
            let mut state = adapter.lock_state();
            state.pipe.as_mut().unwrap().last_used -= ttl;
            assert!(!adapter.reap_idle(ttl), "busy slots must be skipped");
        }
        assert!(!adapter.reap_idle(Duration::ZERO));
        assert_eq!(adapter.child_pid(), Some(old_pid));

        assert!(adapter.reap_idle(ttl));
        assert_eq!(adapter.child_pid(), None);
        assert_eq!(adapter.health().status(), StdioHealthState::Sleeping);
        assert!(!pid_exists(old_pid), "idle child was not reaped");

        let reply = adapter.call_raw("echo", json!({})).unwrap();
        assert_eq!(reply, json!(adapter.child_pid().unwrap()));
        assert_eq!(adapter.generation(), 1);
        assert_eq!(adapter.health().status(), StdioHealthState::Healthy);
    }

    #[test]
    fn a_stalled_sidecar_times_out_the_probe_and_is_killed_and_reaped() {
        // `exec`: the stalled process IS the child, which never answers yet keeps stdout open.
        let adapter = sidecar("exec sleep 60");
        let pid = adapter.child_pid().expect("a live child");
        let (files, elapsed) = timed(|| adapter.validation_auxiliary_files());
        assert!(files.is_empty(), "{files:?}");
        assert!(
            elapsed >= PROBE_TIMEOUT,
            "returned before the deadline: {elapsed:?}"
        );
        assert!(elapsed < PROMPT, "the probe hung for {elapsed:?}");
        assert_eq!(
            adapter.child_pid(),
            None,
            "the stalled child must be retired"
        );
        assert_eq!(adapter.health().status(), StdioHealthState::Unavailable);
        assert!(
            !pid_exists(pid),
            "stalled child {pid} was not killed and reaped"
        );
        // The fail-open answer is cached: no second probe (or timeout) on the startup path.
        let (again, elapsed) = timed(|| adapter.validation_auxiliary_files());
        assert!(again.is_empty(), "{again:?}");
        assert!(elapsed < PROBE_TIMEOUT, "re-probed for {elapsed:?}");
        assert_eq!(
            adapter.child_pid(),
            None,
            "the probe must not respawn the staller"
        );
    }

    #[test]
    fn rpc_timeout_env_parses_default_disable_and_override() {
        assert_eq!(
            super::parse_rpc_timeout(None),
            Some(super::DEFAULT_RPC_TIMEOUT)
        );
        assert_eq!(
            super::parse_rpc_timeout(Some(" ")),
            Some(super::DEFAULT_RPC_TIMEOUT)
        );
        assert_eq!(
            super::parse_rpc_timeout(Some("0")),
            None,
            "0 disables the bound"
        );
        assert_eq!(
            super::parse_rpc_timeout(Some("250")),
            Some(Duration::from_millis(250))
        );
        assert_eq!(
            super::parse_rpc_timeout(Some("soon")),
            Some(super::DEFAULT_RPC_TIMEOUT)
        );
        assert_eq!(super::DEFAULT_RPC_TIMEOUT, Duration::from_mins(2));
    }

    /// #281: a sidecar that hangs on an ordinary (non-probe) RPC used to block its worker slot,
    /// and every call queued behind it, forever. The call now fails closed after the RPC
    /// deadline, the hung child is killed and reaped, and the next call respawns a live one.
    #[test]
    fn a_hung_sidecar_rpc_times_out_and_the_next_call_respawns() {
        // Answers every request except `hang`, on which it stops reading and never replies.
        let script = r#"while IFS= read -r line; do
            case "$line" in *'"method":"hang"'*) exec sleep 60;; esac
            printf '{"id":1,"ok":true,"result":%s}\n' "$$"
        done"#;
        let adapter =
            StdioAdapter::spawn("rust", SoundnessMode::StaticSound, "sh", &["-c", script])
                .expect("spawn the scripted sidecar")
                .with_rpc_timeout(Some(PROBE_TIMEOUT));
        let first = adapter
            .call_raw("echo", json!({}))
            .expect("a live sidecar answers");
        let hung_pid = adapter.child_pid().expect("a live child");
        assert_eq!(first, json!(hung_pid));

        let (reply, elapsed) = timed(|| adapter.call_raw("hang", json!({})));
        let err = reply.expect_err("a hung RPC must fail closed");
        assert!(err.contains("timed out during `hang`"), "{err}");
        assert!(
            elapsed >= PROBE_TIMEOUT,
            "returned before the deadline: {elapsed:?}"
        );
        assert!(elapsed < PROMPT, "the RPC hung for {elapsed:?}");
        assert_eq!(adapter.child_pid(), None, "the hung child must be retired");
        assert!(
            !pid_exists(hung_pid),
            "hung child {hung_pid} was not killed and reaped"
        );

        // The slot is not wedged: the next call respawns a fresh generation and is answered.
        let (next, elapsed) = timed(|| adapter.call_raw("echo", json!({})));
        let pid = adapter.child_pid().expect("respawned");
        assert_eq!(next.expect("the next call is answered"), json!(pid));
        assert_ne!(pid, hung_pid);
        assert!(adapter.generation() >= 1);
        assert!(elapsed < PROMPT, "the next call waited {elapsed:?}");
    }

    #[test]
    fn a_grandchild_holding_stdout_open_never_hangs_the_probe_or_drop() {
        // The background `sleep` inherits stdout, so the pipe stays open after the child is
        // reaped: the stdout reader must be detached, never joined unboundedly.
        let adapter = sidecar("sleep 3 & exec sleep 60");
        let pid = adapter.child_pid().expect("a live child");
        let (files, elapsed) = timed(move || {
            let files = adapter.validation_auxiliary_files();
            drop(adapter);
            files
        });
        assert!(files.is_empty(), "{files:?}");
        assert!(elapsed < PROMPT, "probe + drop hung for {elapsed:?}");
        assert!(
            !pid_exists(pid),
            "stalled child {pid} was not killed and reaped"
        );
    }

    #[test]
    fn an_exiting_sidecar_fails_the_probe_open_promptly() {
        let adapter = sidecar("exit 1");
        let (files, elapsed) = timed(move || {
            let files = adapter.validation_auxiliary_files();
            drop(adapter);
            files
        });
        assert!(files.is_empty(), "{files:?}");
        assert!(elapsed < PROMPT, "probe + drop hung for {elapsed:?}");
    }

    #[test]
    fn a_healthy_sidecar_answers_the_bounded_probe_and_unbounded_calls() {
        let adapter = sidecar(
            r#"while IFS= read -r line; do printf '%s\n' '{"id":1,"ok":true,"result":["build.rs"]}'; done"#,
        );
        let pid = adapter.child_pid().expect("a live child");
        assert_eq!(
            adapter.validation_auxiliary_files(),
            vec!["build.rs".to_owned()]
        );
        let raw = adapter
            .call_raw("echo", json!({}))
            .expect("an unbounded call");
        assert_eq!(raw, json!(["build.rs"]));
        assert_eq!(adapter.child_pid(), Some(pid));
        assert_eq!(adapter.generation(), 0);
        assert_eq!(adapter.health().status(), StdioHealthState::Healthy);
    }

    #[test]
    fn a_sidecar_without_the_probe_keeps_its_worker() {
        let adapter = sidecar(
            r#"while IFS= read -r line; do printf '%s\n' '{"id":1,"ok":false,"error":"unknown method"}'; done"#,
        );
        let pid = adapter.child_pid().expect("a live child");
        assert!(adapter.validation_auxiliary_files().is_empty());
        assert_eq!(
            adapter.child_pid(),
            Some(pid),
            "an `ok: false` reply is not a stall"
        );
        assert_eq!(adapter.health().status(), StdioHealthState::Healthy);
    }
}

#[cfg(all(test, windows))]
mod windows_tests {
    use super::SpawnConfig;
    use std::fs;
    use std::time::Duration;

    #[test]
    fn starts_a_cmd_shim_on_the_sidecar_path() {
        let dir = std::env::temp_dir().join(format!("sace-stdio-shim-{}", std::process::id()));
        fs::create_dir(&dir).expect("create shim directory");
        fs::write(
            dir.join("sace-stdio-test.cmd"),
            "@echo off\r\necho ready\r\n",
        )
        .expect("write sidecar shim");
        let result = SpawnConfig {
            program: "sace-stdio-test".into(),
            args: Vec::new(),
            envs: vec![("PATH".into(), dir.to_string_lossy().into_owned())],
        }
        .spawn_child(0);
        let reply = result.map(|pipe| pipe.replies.recv_timeout(Duration::from_secs(2)));
        fs::remove_dir_all(dir).expect("remove shim directory");
        assert_eq!(
            reply
                .expect("spawn sidecar shim")
                .expect("read a reply before the deadline")
                .expect("read reply from stdout")
                .trim(),
            "ready"
        );
    }
}
