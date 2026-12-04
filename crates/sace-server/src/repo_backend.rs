//! Glue binding each registry [`RepoHandle`] to the HTTP seams: the MCP Streamable HTTP backend
//! ([`McpBackend`]) and VM delta bundles ([`DeltaBackend`]).
//!
//! Transaction-id model: MCP `begin_tx` returns the commit engine's `u64` tx id (owned by the MCP
//! session that opened it and authored by its Bearer agent); `GET /v1/repos/{repo}/tx/{tx_id}/delta`
//! addresses that same id. The id is allocated from the repo's crash-durable `SQLite` sequence
//! (`mcp_tx_seq`, never reset) and bound to its `(agent_id, session_id)` in `mcp_txs` together with
//! its staged state, which is persisted before every acknowledged staging call; a restarted (or
//! reopened) handle re-opens every live tx under its own id (Model 20,
//! `models/durable_tx_restart.qnt`).
//!
//! Durable leases: every MCP tx is ALSO a leased row of the repo's [`DurableTxStore`]
//! (`active_txs`, `tx_<hex>` id) linked to the engine tx id ([`LeaseLink`]). Every later tool
//! call carrying that `tx_id` first renews the lease atomically ([`DurableTxStore::heartbeat`]);
//! an expired (or reaped / REST-aborted) lease is refused with [`rpc_code::LEASE_EXPIRED`]
//! (HTTP `410`) even before the reaper runs. `commit` / `abort` close both sides, and
//! [`RepoHandle::reaper_tick`] aborts the engine tx of every lease whose row is gone, so an
//! abandoned MCP session can never keep a snapshot pinned or a repo handle busy forever.
//!
//! Commits: unless `RegistryConfig::two_phase_max_symbols` is `0`, MCP `commit` runs
//! [`RepoCommitter::two_phase_commit_blocking`] — Phase 1 on a pooled compiler worker holding
//! neither the runtime's server lock nor its store mutex (bounded by `max_queue_depth`, beyond
//! which the call is refused with [`rpc_code::OVERLOADED`] / HTTP `429`), so reads and other
//! sessions' edits proceed while a slow validator runs; Phase 2 is serialized under the repo's
//! commit lock and takes the runtime's (single, shared) writer connection only for the CAS.
//! The engine tx is then closed (and unpinned) through the regular `abort` path so `McpServer`
//! state stays authoritative. On this `SqliteStore` every phase is `O(k)` (closure slices and
//! a delta commit, never a full snapshot), so the two-phase path has no repo-size cap.

use crate::AppState;
use crate::auth::AgentClaims;
use crate::compiler_pool::{
    CommitOutcome, CommitPreconditions, CompilerPool, CompilerPoolError, Phase2Path,
    PreconditionFailed, RepoCommitter, SharedStore,
};
use crate::delta::{self, DeltaBackend, DeltaBundle, DeltaError};
use crate::mcp_http::{
    IdempotencyClaim, IdempotencyLog, McpBackend, TxBinding, TxBindingState, rpc_code, rpc_error,
    tool_response,
};
use crate::registry::{RegistryError, RepoEntry, RepoHandle};
use crate::request_log::{self, log_wait};
use crate::scheduler::CapacitySignal;
use crate::tx_store::{MAX_LEASE_MS, TxStoreError};
use sace_engine::{Clock, CommitError, CommitMeta, ContainerOps, LanguageAdapter, TxHandle};
use sace_mcp::test_runner::RunTestsCall;
use sace_mcp::tool_registry::ToolDescriptor;
use sace_mcp::{McpServer, SharedDepCache, ToolResponse};
use sace_store_sqlite::SqliteStore;
use sace_store_sqlite::durable_tx::{McpTxRow, McpTxState};
use serde_json::{Map, Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};

/// Commit retries the engine performs on a Phase 2 CAS race before reporting a conflict (also
/// the two-phase committer's auto-rebase budget).
const MCP_MAX_RETRIES: u32 = 3;

/// Stale-contract warnings delivered per tool response.
const MCP_MAX_WARNINGS: usize = 20;

/// Warning-cursor sessions kept per repo (matches the HTTP transport's session cap).
const MCP_MAX_SESSIONS: usize = 4096;

/// Staged symbol writes allowed in one transaction.
const MCP_MAX_STAGED_PER_TX: usize = 512;

/// Snapshot cache capacity of the MCP runtime's dedicated store connection.
const MCP_STORE_CACHE_CAP: usize = 32;

/// Warning-cursor key of server-internal tool calls (reaper teardown).
const INTERNAL_SESSION: &str = "sace-server-internal";

/// Idle reader servers kept per repo for pooled reads and detached tx calls (more concurrent
/// calls build extra ones on demand and drop them afterwards). Readers are cheap: they share
/// the runtime's ONE dependency-index cache ([`SharedDepCache`]) and hold no tx between calls.
pub const MCP_MAX_IDLE_READERS: usize = 16;

/// Off-lock routing of MCP tools comes from the single tool registry
/// ([`sace_mcp::tool_registry`], issue #215), never from per-host name tables:
///
/// - [`ToolDescriptor::pooled_read`]: read-only tools that run WITHOUT a `tx_id` on the
///   lock-free pooled read path ([`RepoHandle::mcp_pooled_read`]): reader servers over the
///   repo's pooled read-only WAL connections, never the runtime's server lock or writer
///   connection. A write attempted through the read path is refused (`PooledReads`), so a
///   writer registered as a pooled read fails closed, never racing the writer connection.
/// - [`ToolDescriptor::tx_detached_read`]: read-only tools that, WITH a `tx_id`, run detached
///   ([`RepoHandle::mcp_tx_read`]): the open tx is cloned under a microsecond server lock, then
///   the read runs on a pooled reader holding that copy (issue #64).
/// - [`ToolDescriptor::tx_detached_stage`]: staging tools that, WITH a `tx_id`, run detached
///   ([`RepoHandle::mcp_tx_stage`]): Phase 1 marks the tx busy and clones it under a microsecond
///   server lock; Phase 2 stages on a pooled reader holding that copy, holding NO runtime lock
///   and NO writer connection (`run_codegen` runs its generator subprocess here); Phase 3
///   installs the staged copy over the still-open tx and clears the mark in ONE microsecond
///   critical section. Every one of them only READS the store (a write through the detached
///   path is refused by `PooledReads`, failing closed).
fn descriptor(tool: &str) -> ToolDescriptor {
    ToolDescriptor::of(tool)
}

/// Registered tools whose descriptor satisfies `pred`, in registry order.
#[cfg(test)]
fn registered_tools(pred: fn(ToolDescriptor) -> bool) -> Vec<&'static str> {
    sace_mcp::tool_registry::McpTool::ALL
        .iter()
        .filter(|tool| pred(tool.descriptor()))
        .map(|tool| tool.name())
        .collect()
}

/// Non-Cargo `run_tests` commands (`vitest`, `pytest`, `go test`, `sh -c "echo ok"`, ...) of one
/// repo allowed to run at once. They never take a Cargo slot (nor wait for one): this cap only
/// bounds the scratch workspaces and child process trees a burst of them can create.
const MCP_MAX_NON_CARGO_RUNS: usize = 16;

/// Bounded pool of `run_tests` slots `0..capacity` (stdlib `Mutex` + `Condvar`, no `unsafe`):
/// [`Self::acquire`] hands out the LOWEST free index and blocks while every slot is taken; the
/// [`TestSlot`] guard gives its index back on drop (every exit path, panic unwind included),
/// wakes one waiter and raises the shared [`CapacitySignal`] for queued-test dispatchers.
///
/// The pool OWNS its warm-workspace state: a process-unique `workspace_id` naming its slot
/// workspaces and each used slot's [`sace_mcp::test_runner::WarmSlot`] manifest. Both live and
/// die with the pool (no side table keyed by its address), so two pools never share a workspace
/// and a dropped pool leaves nothing behind.
#[derive(Debug)]
pub struct TestSlotPool {
    free: Mutex<BTreeSet<usize>>,
    returned: Condvar,
    capacity: usize,
    workspace_id: u64,
    slots: Mutex<BTreeMap<usize, sace_mcp::test_runner::WarmSlot>>,
    released: Arc<CapacitySignal>,
}

impl TestSlotPool {
    /// A pool of `capacity` slots (`0` behaves as `1`).
    pub fn new(capacity: usize) -> Self {
        /// Monotonic pool id allocator (never reused within the process).
        static NEXT_WORKSPACE_ID: std::sync::atomic::AtomicU64 =
            std::sync::atomic::AtomicU64::new(0);
        let capacity = capacity.max(1);
        Self {
            free: Mutex::new((0..capacity).collect()),
            returned: Condvar::new(),
            capacity,
            workspace_id: NEXT_WORKSPACE_ID.fetch_add(1, Ordering::Relaxed),
            slots: Mutex::new(BTreeMap::new()),
            released: Arc::new(CapacitySignal::default()),
        }
    }

    /// Raise `signal` (normally the lane scheduler's) whenever a slot comes back.
    #[must_use]
    pub fn with_release_signal(mut self, signal: Arc<CapacitySignal>) -> Self {
        self.released = signal;
        self
    }

    /// This pool's process-unique workspace id (`<repo>-pool-<id>` workspace owners).
    pub fn workspace_id(&self) -> u64 {
        self.workspace_id
    }

    /// The warm manifest of slot `index` (created empty on first use).
    fn warm_state(&self, index: usize) -> sace_mcp::test_runner::WarmSlot {
        self.slots
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .entry(index)
            .or_default()
            .clone()
    }

    /// Slots in the pool.
    pub fn capacity(&self) -> usize {
        self.capacity
    }

    /// Slots free right now.
    pub fn available(&self) -> usize {
        self.free_slots().len()
    }

    /// Take the lowest free slot, waiting for one to be returned while all are taken.
    pub fn acquire(&self) -> TestSlot<'_> {
        let mut free = self.free_slots();
        loop {
            if let Some(index) = free.pop_first() {
                return TestSlot { pool: self, index };
            }
            free = self
                .returned
                .wait(free)
                .unwrap_or_else(PoisonError::into_inner);
        }
    }

    fn free_slots(&self) -> MutexGuard<'_, BTreeSet<usize>> {
        // The free set is only ever popped or extended: a panicked holder leaves it whole.
        self.free.lock().unwrap_or_else(PoisonError::into_inner)
    }
}

/// One held slot of a [`TestSlotPool`], returned to it on drop.
#[derive(Debug)]
pub struct TestSlot<'a> {
    pool: &'a TestSlotPool,
    index: usize,
}

impl TestSlot<'_> {
    /// This slot's index (`0..capacity`).
    pub fn index(&self) -> usize {
        self.index
    }
}

impl Drop for TestSlot<'_> {
    fn drop(&mut self) {
        self.pool.free_slots().insert(self.index);
        self.pool.returned.notify_one();
        self.pool.released.notify();
    }
}

/// Private `CARGO_TARGET_DIR` of Cargo `run_tests` slot `index` of the repo at `repo_root`:
/// `<isolated_cargo_target_dir>/slot-<index>`, outside `repo_root` and persistent across runs,
/// so each slot stays warm (incremental) and no two concurrent Cargo runs ever share one.
pub fn slot_target_dir(repo_root: Option<&std::path::Path>, index: usize) -> std::path::PathBuf {
    sace_mcp::test_runner::isolated_cargo_target_dir(repo_root).join(format!("slot-{index}"))
}

/// Shells whose `-c` / `/C` / `-Command` argument is a script of further commands.
const SHELL_PROGRAMS: [&str; 9] = [
    "sh",
    "bash",
    "dash",
    "zsh",
    "ksh",
    "fish",
    "cmd",
    "powershell",
    "pwsh",
];

/// Programs that run one of their own arguments as the next command (`env K=V cargo`,
/// `xargs -n1 cargo`, `timeout 60 cargo`, `command -v cargo`).
const COMMAND_WRAPPERS: [&str; 11] = [
    "env", "xargs", "nice", "nohup", "time", "timeout", "command", "exec", "stdbuf", "ionice",
    "sudo",
];

/// Shell keywords that may precede a command word.
const SHELL_KEYWORDS: [&str; 9] = [
    "if", "then", "else", "elif", "do", "while", "until", "!", "{",
];

/// A program word's file name without directory or `.exe` (`/usr/bin/cargo.exe` -> `cargo`).
fn program_name(word: &str) -> &str {
    let file = word.rsplit(['/', '\\']).next().unwrap_or(word);
    file.strip_suffix(".exe").unwrap_or(file)
}

/// `cargo`, `rustc`, `rustup` or a `cargo-<subcommand>` binary.
fn is_cargo_program(word: &str) -> bool {
    let name = program_name(word);
    matches!(name, "cargo" | "rustc" | "rustup") || name.starts_with("cargo-")
}

/// `NAME=value` shell assignment prefix.
fn is_assignment(word: &str) -> bool {
    word.split_once('=').is_some_and(|(name, _)| {
        !name.is_empty() && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
    })
}

/// `true` when the command line `words` (program first) runs Cargo: the program itself, the
/// command a wrapper runs, or a command of a shell's `-c` script ([`shell_commands`]). Only
/// command positions count: a `cargo` argument of `pytest` or `echo` is not a Cargo run.
fn runs_cargo(words: &[&str]) -> bool {
    let start = words
        .iter()
        .position(|word| !is_assignment(word) && !SHELL_KEYWORDS.contains(word));
    let Some((program, rest)) = start.and_then(|i| words.get(i..)?.split_first()) else {
        return false;
    };
    let name = program_name(program);
    if is_cargo_program(name) {
        return true;
    }
    if SHELL_PROGRAMS.contains(&name.to_ascii_lowercase().as_str()) {
        return rest
            .iter()
            .skip_while(|word| {
                !matches!(
                    word.to_ascii_lowercase().as_str(),
                    "-c" | "-lc" | "-ec" | "-xc" | "/c" | "/k" | "-command"
                )
            })
            .nth(1)
            .is_some_and(|script| {
                shell_commands(script).iter().any(|command| {
                    let words: Vec<&str> = command.iter().map(String::as_str).collect();
                    runs_cargo(&words)
                })
            });
    }
    // A wrapper runs the command starting at one of its later arguments (after its own options
    // and their values): any such suffix that runs Cargo counts.
    COMMAND_WRAPPERS.contains(&name)
        && (0..rest.len()).any(|i| rest.get(i..).is_some_and(runs_cargo))
}

/// The simple commands of a shell script, each as its words (quotes removed). Commands end at
/// `;`, `&`, `|`, newlines, parentheses, braces, backticks and `$(`, so `cd x && cargo test`,
/// `(cargo build)|tail` and `X=$(cargo metadata)` each expose `cargo` in command position.
fn shell_commands(script: &str) -> Vec<Vec<String>> {
    let mut commands = Vec::new();
    let mut command: Vec<String> = Vec::new();
    let mut word = String::new();
    let mut quote: Option<char> = None;
    let mut chars = script.chars().peekable();
    let end_word = |word: &mut String, command: &mut Vec<String>| {
        if !word.is_empty() {
            command.push(std::mem::take(word));
        }
    };
    while let Some(c) = chars.next() {
        if let Some(open) = quote {
            if c == open {
                quote = None;
            } else {
                word.push(c);
            }
            continue;
        }
        match c {
            '\'' | '"' => quote = Some(c),
            '$' if chars.peek() == Some(&'(') => {
                chars.next();
                end_word(&mut word, &mut command);
                commands.push(std::mem::take(&mut command));
            }
            ';' | '&' | '|' | '\n' | '(' | ')' | '{' | '}' | '`' => {
                end_word(&mut word, &mut command);
                commands.push(std::mem::take(&mut command));
            }
            c if c.is_whitespace() => end_word(&mut word, &mut command),
            c => word.push(c),
        }
    }
    end_word(&mut word, &mut command);
    commands.push(command);
    commands.retain(|command| !command.is_empty());
    commands
}

/// `true` when a `run_tests` call (its MCP `command` / `args`) is a Cargo / Rust build: the
/// command itself is `cargo` / `rustc` / `rustup`, or a word of any argument names one, which
/// covers shell wrappers (`sh -c "cd x && cargo test"`), `env K=V cargo ...` and `xargs cargo`.
/// Deliberately biased toward Cargo: a false positive only waits for a Cargo slot. Wrappers that
/// hide their cargo call (`make test`, `npm run test`) count as non-Cargo runs and keep the
/// shared default target dir.
fn is_cargo_run(args: &Value) -> bool {
    fn strings(value: Option<&Value>) -> Vec<&str> {
        value
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
            .filter_map(Value::as_str)
            .collect()
    }
    let mut single: Vec<&str> = args
        .get("command")
        .and_then(Value::as_str)
        .into_iter()
        .collect();
    single.extend(strings(args.get("args")));
    let compound = args
        .get("commands")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .any(|command| runs_cargo(&strings(Some(command))));
    // `sgp`'s unresolved suite falls back to `cargo test ...` (`sgp::cargo_suite_fallback`).
    let cargo_suite = args.get("sgp_cargo_suite_fallback") == Some(&Value::Bool(true))
        && args
            .get("suite")
            .and_then(Value::as_str)
            .and_then(sace_mcp::sgp::cargo_suite_fallback)
            .is_some_and(|words| runs_cargo(&words));
    runs_cargo(&single) || compound || cargo_suite
}

/// [`runs_cargo`] over a planned run's command words (one command, or a compound batch).
fn planned_run_is_cargo(pending: &RunTestsCall) -> bool {
    runs_cargo(&pending.command_words().collect::<Vec<_>>())
}

/// The durable lease backing one open MCP transaction.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeaseLink {
    /// `tx_<hex>` row id in the repo's `active_txs`.
    pub durable_tx_id: String,
    /// Owner (the Bearer agent that ran `begin_tx`).
    pub agent_id: String,
    /// Lease length granted on `begin_tx` and on every heartbeat.
    pub lease_ms: u64,
}

/// Outcome of one [`RepoHandle::reaper_tick`].
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct ReaperTick {
    /// Expired durable leases deleted (and unpinned) by this pass.
    pub leases_reaped: usize,
    /// In-memory MCP engine txs aborted (and unpinned) because their lease row is gone.
    pub mcp_txs_aborted: usize,
    /// Durable leased txs still open after the pass.
    pub live_leases: usize,
}

/// Per-repo MCP runtime: one stateful [`McpServer`] (open txs) plus a dedicated writer
/// connection to the repo DB, because the engine needs `&mut dyn ObjectStore`. Stateful calls
/// serialize on one mutex, mirroring the single-threaded `sace-mcp` model, except a commit's
/// Phase 1 / Phase 2 and a `run_tests` command (planned under the lock, run without it, in a
/// [`TestSlotPool`] slot).
/// Tx-free reads ([`ToolDescriptor::pooled_read`]) take neither: they run in parallel on idle reader
/// servers over the repo's pooled read-only WAL connections.
pub struct McpRuntime {
    repo_id: String,
    inner: Mutex<McpInner>,
    /// The runtime's ONE writer connection, shared by tool calls and the committer's Phase 2:
    /// a second writer connection to the same WAL DB races deferred-transaction upgrades
    /// (`SQLITE_BUSY` "database is locked") under swarm load.
    store: Arc<Mutex<SqliteStore>>,
    /// Slots of Cargo `run_tests` ([`is_cargo_run`]), each held for a whole run (plan +
    /// command), and ONLY by `run_tests`: up to `test_slots_per_repo` Cargo runs overlap, slot
    /// `i` building into its own warm `CARGO_TARGET_DIR` ([`slot_target_dir`]), so concurrent
    /// `cargo test`s of different workspaces never share a target dir (where they would execute
    /// each other's test binaries). Reads, edits and commits never take one.
    cargo_slots: TestSlotPool,
    /// Slots of every other `run_tests` (at most [`MCP_MAX_NON_CARGO_RUNS`] at once): they keep
    /// the default target dir and never wait for a Cargo slot.
    other_slots: TestSlotPool,
    /// Engine tx id -> (durable lease, last known `lease_expires_at_ms`).
    leases: Mutex<BTreeMap<u64, (LeaseLink, u64)>>,
    /// Session key -> that session's stale-contract warning cursor (at most
    /// `MCP_MAX_SESSIONS`, oldest key evicted first). Owned HERE, not by the stateful server,
    /// so pooled reads (no `inner` lock) and stateful calls advance ONE cursor per session:
    /// a stateful call holds its session's slot for the whole call, a pooled read only for its
    /// warnings step. Lock order: `inner` -> `store` -> one slot; the map lock is never held
    /// while a slot is locked.
    cursors: Mutex<BTreeMap<String, Arc<Mutex<sace_mcp::apply_edits::SessionCursor>>>>,
    /// Idle reader servers for pooled reads and detached tx calls (at most
    /// [`MCP_MAX_IDLE_READERS`]; none holds a tx while idle).
    readers: Mutex<Vec<McpServer>>,
    /// ONE read-only dependency-index cache shared by the stateful server and every reader.
    dep_cache: SharedDepCache,
    /// Held for a whole off-lock `export_git`, and ONLY by it: exports of this repo never
    /// interleave their file writes (they used to serialize on `inner`), while every other
    /// call proceeds.
    export_slot: Mutex<()>,
    /// `run_tests` scaffold root, also given to every reader server.
    repo_root: Option<std::path::PathBuf>,
    /// Soft tx-size advisory threshold, also given to every reader server.
    tx_warn_threshold: usize,
    /// Opt-in `gc_sweep` scratch sweep, also given to every reader server.
    scratch_gc: Option<sace_mcp::scratch_gc::ScratchGcConfig>,
    /// Shutdown admission gate of the test target dirs (shared with the server's
    /// `ScratchMaintenance`): every `run_tests` holds a reservation while it may write one.
    test_targets: Arc<crate::scratch_maintenance::TestTargetGate>,
    /// Two-phase committer: Phase 1 on the pool with no runtime / store lock, Phase 2 under its
    /// commit lock + the store mutex only (never the `inner` server lock).
    committer: RepoCommitter,
    clock: Arc<dyn Clock>,
    default_lease_ms: u64,
    /// `commit` via [`RepoCommitter`] unless `0` (debugging). The symbol cap never applies to
    /// this `SqliteStore`: its two-phase commit is `O(k)` end to end.
    two_phase_max_symbols: usize,
    /// Set once a commit saw the repo above `two_phase_max_symbols`: later commits go straight
    /// to the engine's O(k) delta commit (no wasted full-snapshot load).
    large_repo: AtomicBool,
    /// Process-wide lane scheduler (issue #101): every `run_tests` / `commit` / `preview_tx`
    /// holds one of its permits for the whole call (`McpRuntime::with_scheduler`).
    pub(crate) scheduler: Arc<crate::scheduler::LaneScheduler>,
    /// Bounded sliding-window tracker for repeated concurrent write conflicts (#197).
    hot_symbols: Mutex<hot_symbol::HotSymbolTracker>,
}

/// State guarded by [`McpRuntime`]'s mutex.
struct McpInner {
    server: McpServer,
    presence: BTreeMap<u64, TxPresence>,
    /// Engine txs whose commit is in flight: every other call on them is refused until it ends,
    /// so a staged write can never race (and be lost by) a landing commit.
    committing: BTreeSet<u64>,
    /// Engine txs with a detached staging call in flight ([`RepoHandle::mcp_tx_stage`]): a
    /// commit, another staging call or any other mutating call on the SAME tx is refused
    /// ([`TxBusy`]) until it lands, so no staged write is ever lost. `abort` (and the reaper)
    /// still close the tx; the in-flight call then reports `tx not found` and stages nothing.
    mutating: BTreeSet<u64>,
}

impl std::fmt::Debug for McpRuntime {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("McpRuntime")
            .field("committer", &self.committer)
            .field("default_lease_ms", &self.default_lease_ms)
            .finish_non_exhaustive()
    }
}

/// A tx-scoped call refused because the tx is mid-commit (or, for mutating calls, mid-stage).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TxBusy;

/// Marks one engine tx as committing; clears the mark on drop (every exit path).
struct CommitGuard<'a> {
    runtime: &'a McpRuntime,
    tx_id: u64,
}

impl Drop for CommitGuard<'_> {
    fn drop(&mut self) {
        self.runtime.lock().committing.remove(&self.tx_id);
    }
}

/// Marks one engine tx as having a detached staging call in flight ([`McpInner::mutating`]).
/// [`Self::land`] clears it together with installing the staged copy; on any other exit
/// (pool overload, panic) the drop clears it. Never dropped while `inner` is held.
struct StageGuard<'a> {
    runtime: &'a McpRuntime,
    tx_id: u64,
    armed: bool,
}

impl StageGuard<'_> {
    /// Install `staged` (the detached copy as the staging call left it) over the still-open tx
    /// and clear the busy mark in ONE critical section. `Err` (`tx not found`) when the tx was
    /// aborted or reaped meanwhile: nothing is staged then.
    fn land(
        mut self,
        staged: Option<TxHandle>,
        containers: Option<BTreeSet<String>>,
        requested: &BTreeSet<&str>,
    ) -> Result<Vec<sace_engine::warnings::InFlightOverlap>, String> {
        let tx_id = self.tx_id;
        let mut inner = self.runtime.lock();
        inner.mutating.remove(&tx_id);
        self.armed = false;
        let gone = || format!("tx not found: {tx_id}");
        let tx = staged.ok_or_else(gone)?;
        let previous = inner
            .server
            .commit_engine()
            .active_tx(tx_id)
            .ok_or_else(gone)?;
        let mut changed = BTreeSet::new();
        let mut symbol_ids = BTreeSet::new();
        if containers.is_some() {
            for (id, version) in &tx.writes {
                symbol_ids.insert(id.clone());
                if requested.contains(id.as_str()) || previous.writes.get(id) != Some(version) {
                    changed.insert(id.clone());
                }
            }
        }
        inner.server.restore_detached_tx(tx).map_err(|_| gone())?;
        if let Some(containers) = containers
            && let Some(presence) = inner.presence.get_mut(&tx_id)
        {
            presence.symbol_ids = symbol_ids;
            presence.containers = containers;
        }
        Ok(presence::in_flight_overlaps(&inner, tx_id, &changed))
    }
}

impl Drop for StageGuard<'_> {
    fn drop(&mut self) {
        if self.armed {
            self.runtime.lock().mutating.remove(&self.tx_id);
        }
    }
}

/// `(reply, open txs before, open txs after)` of one runtime call.
type Counted = (Option<Value>, usize, usize);

impl McpRuntime {
    /// Open the runtime for `entry`: its own `SqliteStore` connection and a fresh `McpServer`,
    /// plus a two-phase committer (own writer connection) over the repo's `compiler_pool`.
    /// `tx_warn_threshold` is the server's soft tx-size advisory threshold (`0` = off).
    pub fn open(
        entry: &RepoEntry,
        compiler_pool: &CompilerPool,
        guard_adapter: &Arc<dyn LanguageAdapter>,
        clock: &Arc<dyn Clock>,
        default_lease_ms: u64,
        two_phase_max_symbols: usize,
        tx_warn_threshold: usize,
    ) -> Result<Self, RegistryError> {
        let open = |cap: usize| {
            SqliteStore::open(&entry.db_path, cap).map_err(|e| RegistryError::Store {
                repo_id: entry.repo_id.clone(),
                message: e.to_string(),
            })
        };
        let store = Arc::new(Mutex::new(open(MCP_STORE_CACHE_CAP)?));
        let commit_store: SharedStore = store.clone();
        let dep_cache = SharedDepCache::new();
        let server = mcp_server(
            clock,
            entry.repo_root.as_ref(),
            tx_warn_threshold,
            &dep_cache,
        );
        let committer = RepoCommitter::new(
            commit_store,
            compiler_pool.clone(),
            Arc::clone(guard_adapter),
        )
        .with_max_auto_rebases(MCP_MAX_RETRIES)
        .with_max_symbols(Some(two_phase_max_symbols));
        Ok(Self {
            repo_id: entry.repo_id.clone(),
            inner: Mutex::new(McpInner {
                server,
                presence: BTreeMap::new(),
                committing: BTreeSet::new(),
                mutating: BTreeSet::new(),
            }),
            store,
            cargo_slots: TestSlotPool::new(crate::default_test_slots()),
            other_slots: TestSlotPool::new(MCP_MAX_NON_CARGO_RUNS),
            leases: Mutex::new(BTreeMap::new()),
            cursors: Mutex::new(BTreeMap::new()),
            readers: Mutex::new(Vec::new()),
            dep_cache,
            export_slot: Mutex::new(()),
            repo_root: entry.repo_root.clone(),
            tx_warn_threshold,
            scratch_gc: None,
            test_targets: Arc::new(crate::scratch_maintenance::TestTargetGate::new()),
            committer,
            clock: Arc::clone(clock),
            default_lease_ms,
            two_phase_max_symbols,
            large_repo: AtomicBool::new(false),
            scheduler: Arc::new(crate::scheduler::LaneScheduler::unbounded()),
            hot_symbols: Mutex::new(hot_symbol::HotSymbolTracker::default()),
        })
    }

    /// Guard this repo's test target dirs with `gate` (the registry's shutdown gate).
    #[must_use]
    pub fn with_test_targets(
        mut self,
        gate: Arc<crate::scratch_maintenance::TestTargetGate>,
    ) -> Self {
        self.test_targets = gate;
        self
    }

    /// Opt this repo's MCP servers (the stateful one and every reader) in to the `gc_sweep`
    /// scratch sweep; `None` keeps it off.
    #[must_use]
    pub fn with_scratch_gc(
        mut self,
        config: Option<sace_mcp::scratch_gc::ScratchGcConfig>,
    ) -> Self {
        self.inner
            .get_mut()
            .unwrap_or_else(PoisonError::into_inner)
            .server
            .set_scratch_gc(config.clone());
        self.scratch_gc = config;
        self
    }

    /// Raise `signal` whenever one of this repo's test slots comes back (the lane scheduler's
    /// [`CapacitySignal`], so queued tests of every repo wake on any released capacity).
    pub(crate) fn attach_capacity_signal(&mut self, signal: &Arc<CapacitySignal>) {
        for pool in [&mut self.cargo_slots, &mut self.other_slots] {
            pool.released = Arc::clone(signal);
        }
    }

    /// Keep shutdown cleanup out of the test target dirs while a test may write them; `None`
    /// once the server is shutting down.
    pub(crate) fn reserve_test_target(
        &self,
    ) -> Option<crate::scratch_maintenance::TestTargetReservation<'_>> {
        self.test_targets.reserve()
    }

    /// Read the repo's per-machine `local.toml` (#142) from `path` on every `run_tests(suite)`.
    #[must_use]
    pub fn with_local_config_path(mut self, path: impl Into<std::path::PathBuf>) -> Self {
        self.inner
            .get_mut()
            .unwrap_or_else(PoisonError::into_inner)
            .server
            .set_local_config_path(path);
        self
    }

    /// The repo's resolved `[bridges.git]` through the one strict resolver (#193,
    /// [`sace_mcp::repo_config::resolve_git_bridge`]): `main`'s `sace.toml` of `store` overlaid by
    /// this repo's `local.toml`.
    pub fn git_bridge_strict(
        &self,
        store: &dyn sace_engine::ObjectStore,
    ) -> Result<sace_mcp::repo_config::GitBridge, String> {
        self.lock().server.git_bridge_strict(store)
    }

    /// The repo's `local.toml` (#142), read now.
    pub fn local_config(&self) -> Result<Option<sace_mcp::repo_config::LocalConfig>, String> {
        self.lock().server.local_config()
    }

    fn lock(&self) -> MutexGuard<'_, McpInner> {
        // Every critical section is a whole `handle_jsonrpc` call; the server stays consistent.
        let started = request_log::now();
        let guard = self.inner.lock().unwrap_or_else(PoisonError::into_inner);
        log_wait(&self.repo_id, "repo_runtime_lock", started);
        guard
    }

    fn store_lock(&self) -> MutexGuard<'_, SqliteStore> {
        // Store calls leave the connection consistent (each write is its own SQL transaction).
        let started = request_log::now();
        let guard = self.store.lock().unwrap_or_else(PoisonError::into_inner);
        log_wait(&self.repo_id, "repo_store_lock", started);
        guard
    }

    fn lease_table(&self) -> MutexGuard<'_, BTreeMap<u64, (LeaseLink, u64)>> {
        self.leases.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Handle one JSON-RPC message; also returns the open-tx count before and after it.
    pub fn dispatch_runtime_rpc(
        &self,
        adapter: &dyn LanguageAdapter,
        session_key: &str,
        msg: &Value,
    ) -> Counted {
        let mut inner = self.lock();
        self.run_locked(&mut inner, adapter, session_key, msg)
    }

    /// Run one message with the server lock held (`inner`) and the store mutex taken inside it
    /// (lock order: `inner` -> `store`; Phase 2 takes only `store`).
    fn run_locked(
        &self,
        inner: &mut McpInner,
        adapter: &dyn LanguageAdapter,
        session_key: &str,
        msg: &Value,
    ) -> Counted {
        self.run_locked_guarded(
            inner,
            adapter,
            session_key,
            msg,
            None,
            sace_model::policy::CallerPolicyScope::unrestricted_admin(),
        )
    }

    fn run_locked_guarded(
        &self,
        inner: &mut McpInner,
        adapter: &dyn LanguageAdapter,
        session_key: &str,
        msg: &Value,
        guard: Option<(&TxHandle, &sace_mcp::apply_edits::ApplyReadSet)>,
        scope: sace_model::policy::CallerPolicyScope,
    ) -> Counted {
        let server = &mut inner.server;
        let mut store = self.store_lock();
        let before = server.commit_engine().active_tx_count();
        if let Some((tx, reads)) = guard {
            let rejection = match reads.conflict(&*store, tx) {
                Ok(Some(conflict)) => Some(conflict.into_result()),
                Ok(None) => None,
                Err(error) => Some(json!({ "error": error.to_string() })),
            };
            if let Some(rejection) = rejection {
                let id = msg.get("id").cloned().unwrap_or(Value::Null);
                let reply = tool_reply(id, false, no_warnings(), rejection);
                return (Some(reply), before, before);
            }
        }
        server.set_caller_policy_scope(scope);
        let reply = self.with_session_cursor(server, session_key, |server| {
            server.handle_jsonrpc(&mut *store, adapter, session_key, msg)
        });
        let after = server.commit_engine().active_tx_count();
        (reply, before, after)
    }

    /// [`Self::handle_jsonrpc`] for a call scoped to `tx_id`, refused while that tx commits or
    /// has a detached staging call in flight (the call may mutate the tx).
    fn handle_tx_jsonrpc(
        &self,
        adapter: &dyn LanguageAdapter,
        session_key: &str,
        msg: &Value,
        tx_id: u64,
    ) -> Result<Counted, TxBusy> {
        let mut inner = self.lock();
        if inner.committing.contains(&tx_id) || inner.mutating.contains(&tx_id) {
            return Err(TxBusy);
        }
        Ok(self.run_locked(&mut inner, adapter, session_key, msg))
    }

    /// [`Self::handle_jsonrpc`] for `abort` of `tx_id`: refused only while that tx commits. An
    /// abort during a detached staging call closes the tx; that call then lands nothing and
    /// reports `tx not found` ([`StageGuard::land`]).
    fn handle_abort_jsonrpc(
        &self,
        adapter: &dyn LanguageAdapter,
        session_key: &str,
        msg: &Value,
        tx_id: u64,
    ) -> Result<Counted, TxBusy> {
        let mut inner = self.lock();
        if inner.committing.contains(&tx_id) {
            return Err(TxBusy);
        }
        Ok(self.run_locked(&mut inner, adapter, session_key, msg))
    }

    /// Phase 1 of a detached tx call: under a microsecond server lock, refuse a busy tx and
    /// clone it (`Ok(None)`: not an open tx). With `stage`, the tx is also marked mutating
    /// until the returned guard lands or drops; a second staging call on it is refused.
    fn detach_tx(
        &self,
        tx_id: u64,
        stage: bool,
    ) -> Result<Option<(TxHandle, Option<StageGuard<'_>>)>, TxBusy> {
        let mut inner = self.lock();
        if inner.committing.contains(&tx_id) || (stage && inner.mutating.contains(&tx_id)) {
            return Err(TxBusy);
        }
        let Some(tx) = inner.server.commit_engine().active_tx(tx_id).cloned() else {
            return Ok(None);
        };
        if stage {
            inner.mutating.insert(tx_id);
        }
        drop(inner);
        // Built only after `inner` is released: its drop locks `inner`.
        let guard = stage.then_some(StageGuard {
            runtime: self,
            tx_id,
            armed: true,
        });
        Ok(Some((tx, guard)))
    }

    /// Mark `tx_id` as committing and snapshot its handle (`Ok(None)`: not an open tx).
    /// Refused while it commits already or has a detached staging call in flight.
    fn begin_commit(&self, tx_id: u64) -> Result<(CommitGuard<'_>, Option<TxHandle>), TxBusy> {
        let mut inner = self.lock();
        if inner.mutating.contains(&tx_id) || !inner.committing.insert(tx_id) {
            return Err(TxBusy);
        }
        let tx = inner.server.commit_engine().active_tx(tx_id).cloned();
        drop(inner);
        Ok((
            CommitGuard {
                runtime: self,
                tx_id,
            },
            tx,
        ))
    }

    /// Clone of open engine tx `tx_id`.
    pub fn tx_snapshot(&self, tx_id: u64) -> Option<TxHandle> {
        self.lock().server.commit_engine().active_tx(tx_id).cloned()
    }

    /// Open engine txs right now.
    pub fn open_tx_count(&self) -> usize {
        self.lock().server.commit_engine().active_tx_count()
    }

    /// The durable lease linked to engine tx `tx_id`.
    pub fn lease_of(&self, tx_id: u64) -> Option<LeaseLink> {
        self.lease_table().get(&tx_id).map(|(link, _)| link.clone())
    }

    /// Every `(engine tx id, lease)` link.
    pub fn leases_snapshot(&self) -> Vec<(u64, LeaseLink)> {
        self.lease_table()
            .iter()
            .map(|(id, (link, _))| (*id, link.clone()))
            .collect()
    }

    fn lease_entry(&self, tx_id: u64) -> Option<(LeaseLink, u64)> {
        self.lease_table().get(&tx_id).cloned()
    }

    fn link_lease(&self, tx_id: u64, link: LeaseLink, expires_at_ms: u64) {
        self.lease_table().insert(tx_id, (link, expires_at_ms));
    }

    fn renewed_lease(&self, tx_id: u64, expires_at_ms: u64) {
        if let Some((_, deadline)) = self.lease_table().get_mut(&tx_id) {
            *deadline = expires_at_ms;
        }
    }

    fn unlink_lease(&self, tx_id: u64) -> Option<LeaseLink> {
        self.lease_table().remove(&tx_id).map(|(link, _)| link)
    }

    /// The two-phase committer (Phase 1 pool + serialized Phase 2).
    pub fn committer(&self) -> &RepoCommitter {
        &self.committer
    }

    /// Delta bundle of open MCP transaction `tx_id`, which `agent_id` must own.
    pub fn tx_delta(
        &self,
        adapter: &dyn LanguageAdapter,
        agent_id: &str,
        tx_id: u64,
    ) -> Result<DeltaBundle, DeltaError> {
        let inner = self.lock();
        let tx = inner
            .server
            .commit_engine()
            .active_tx(tx_id)
            .ok_or_else(|| DeltaError::TxNotFound(tx_id.to_string()))?;
        if tx.agent_id != agent_id {
            return Err(DeltaError::Forbidden(format!(
                "tx {tx_id} is not an open transaction of agent `{agent_id}`"
            )));
        }
        let store = self.store_lock();
        delta::compute_tx_delta(
            &*store,
            adapter,
            &tx.base_snapshot_id,
            &tx.writes,
            ContainerOps {
                writes: &tx.container_writes,
                deleted: &tx.deleted_containers,
            },
        )
    }
}

impl McpRuntime {
    fn admit_lane(
        &self,
        lane: crate::scheduler::JobLane,
        class: crate::scheduler::TestClass,
    ) -> Result<crate::scheduler::BudgetPermit, crate::scheduler::AdmissionRejected> {
        let started = request_log::now();
        let permit = self.scheduler().admit_lane(lane, class);
        log_wait(&self.repo_id, "scheduler_lane", started);
        permit
    }

    /// Allow `slots` concurrent Cargo `run_tests` on this repo (`0` behaves as `1`;
    /// `RegistryConfig::test_slots_per_repo`). Call it before the runtime serves any call.
    pub fn with_test_slots(mut self, slots: usize) -> Self {
        let signal = Arc::clone(&self.cargo_slots.released);
        self.cargo_slots = TestSlotPool::new(slots).with_release_signal(signal);
        self
    }

    /// Acquire an exclusive warm workspace. Cargo calls also get the slot's private target.
    fn test_slot(&self, repo_id: &str, is_cargo: bool) -> WarmTestSlot<'_> {
        let pool = if is_cargo {
            &self.cargo_slots
        } else {
            &self.other_slots
        };
        let started = request_log::now();
        let slot = pool.acquire();
        log_wait(repo_id, "test_workspace", started);
        warm_test_slot(self.repo_root.as_deref(), repo_id, is_cargo, slot)
    }

    /// Phase A of a lock-free `run_tests`: validate and plan the run under the server lock and
    /// the store mutex (lock order `inner` -> `store`, as in [`Self::run_locked`]), and return
    /// with BOTH released. The test command therefore never blocks reads, edits or commits of
    /// other sessions on this repo. Refused while `tx_id` is committing.
    fn begin_run_tests(
        &self,
        adapter: &dyn LanguageAdapter,
        session_key: &str,
        args: &Value,
        tx_id: Option<u64>,
    ) -> Result<RunTestsCall, TxBusy> {
        let mut inner = self.lock();
        if tx_id.is_some_and(|id| inner.committing.contains(&id)) {
            return Err(TxBusy);
        }
        let mut store = self.store_lock();
        Ok(
            self.with_session_cursor(&mut inner.server, session_key, |server| {
                server.begin_run_tests(&mut *store, adapter, session_key, args)
            }),
        )
    }
}

impl McpRuntime {
    /// `session_key`'s warning-cursor slot, created (evicting the oldest key at
    /// `MCP_MAX_SESSIONS`, like `McpServer`'s own session table) on first use.
    fn cursor_slot(&self, session_key: &str) -> Arc<Mutex<sace_mcp::apply_edits::SessionCursor>> {
        let mut slots = self.cursors.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(slot) = slots.get(session_key) {
            return Arc::clone(slot);
        }
        if slots.len() >= MCP_MAX_SESSIONS
            && let Some(oldest) = slots.keys().next().cloned()
        {
            slots.remove(&oldest);
        }
        let slot = Arc::new(Mutex::new(sace_mcp::apply_edits::SessionCursor::new(
            MCP_MAX_WARNINGS,
        )));
        slots.insert(session_key.to_string(), Arc::clone(&slot));
        slot
    }

    /// Run `call` on `server` with `session_key`'s cursor attached (and detached again after),
    /// holding that session's slot throughout: the stateful half of the shared-cursor protocol.
    fn with_session_cursor<R>(
        &self,
        server: &mut McpServer,
        session_key: &str,
        call: impl FnOnce(&mut McpServer) -> R,
    ) -> R {
        let slot = self.cursor_slot(session_key);
        // A panicked holder left the cursor whole (it was only being read or replaced).
        let mut cursor = slot.lock().unwrap_or_else(PoisonError::into_inner);
        let attached = std::mem::replace(
            &mut *cursor,
            sace_mcp::apply_edits::SessionCursor::new(MCP_MAX_WARNINGS),
        );
        server.put_warning_cursor(session_key, attached);
        let out = call(server);
        if let Some(detached) = server.take_warning_cursor(session_key) {
            *cursor = detached;
        }
        out
    }

    /// An idle reader server for one pooled read (a new one when every reader is busy).
    fn checkout_reader(&self) -> McpServer {
        let idle = self
            .readers
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .pop();
        idle.unwrap_or_else(|| {
            mcp_server(
                &self.clock,
                self.repo_root.as_ref(),
                self.tx_warn_threshold,
                &self.dep_cache,
            )
            .with_scratch_gc(self.scratch_gc.clone())
        })
    }

    /// Idle reader servers right now (never above [`MCP_MAX_IDLE_READERS`]).
    pub fn idle_readers(&self) -> usize {
        self.readers
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .len()
    }

    /// The dependency-index cache shared by this runtime's stateful server and every reader.
    pub fn dep_cache(&self) -> &SharedDepCache {
        &self.dep_cache
    }

    /// `true` when every idle reader AND the stateful server share [`Self::dep_cache`].
    pub fn readers_share_dep_cache(&self) -> bool {
        let shared = |server: &McpServer| server.dep_cache().ptr_eq(&self.dep_cache);
        shared(&self.lock().server)
            && self
                .readers
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .iter()
                .all(shared)
    }

    /// The repo's `export_git` slot (one export at a time per repo; see `export_slot`).
    fn export_slot(&self) -> MutexGuard<'_, ()> {
        // Guards no data: a panicked holder leaves nothing inconsistent.
        self.export_slot
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
    }

    /// Return `reader` to the idle pool (dropped beyond `MCP_MAX_IDLE_READERS`).
    fn return_reader(&self, reader: McpServer) {
        let mut idle = self.readers.lock().unwrap_or_else(PoisonError::into_inner);
        if idle.len() < MCP_MAX_IDLE_READERS {
            idle.push(reader);
        }
    }
}

/// A fresh [`McpServer`] with this server's limits: the stateful one of [`McpRuntime::open`]
/// and every pooled reader, all sharing `dep_cache`.
fn mcp_server(
    clock: &Arc<dyn Clock>,
    repo_root: Option<&std::path::PathBuf>,
    tx_warn_threshold: usize,
    dep_cache: &SharedDepCache,
) -> McpServer {
    let server = McpServer::with_limits(
        MCP_MAX_RETRIES,
        MCP_MAX_WARNINGS,
        MCP_MAX_SESSIONS,
        MCP_MAX_STAGED_PER_TX,
    )
    .with_stable_pin_prefix("mcp-server")
    .with_clock(Arc::clone(clock))
    .with_tx_warn_threshold(tx_warn_threshold)
    .with_shared_dep_cache(dep_cache.clone());
    match repo_root {
        Some(root) => server.with_repo_root(root.clone()),
        None => server,
    }
}

/// A parsed `tools/call` request.
struct ToolCall<'a> {
    id: Value,
    tool: &'a str,
    args: &'a Value,
    tx_id: Option<u64>,
    claims: Option<&'a AgentClaims>,
}

impl<'a> ToolCall<'a> {
    fn policy_scope(&self) -> sace_model::policy::CallerPolicyScope {
        self.claims.map_or_else(
            sace_model::policy::CallerPolicyScope::unrestricted_admin,
            AgentClaims::policy_scope,
        )
    }

    fn parse(msg: &'a Value) -> Option<Self> {
        if msg.get("method").and_then(Value::as_str) != Some("tools/call") {
            return None;
        }
        let id = msg.get("id")?.clone();
        let params = msg.get("params")?;
        let tool = params.get("name").and_then(Value::as_str)?;
        let args = params.get("arguments").unwrap_or(&Value::Null);
        Some(Self {
            id,
            tool,
            args,
            tx_id: args.get("tx_id").and_then(Value::as_u64),
            claims: None,
        })
    }
}

/// `true` when `warnings` is the empty `WarningDelivery` (`shown: []`, `overflow_count: 0`, no
/// sibling advisories).
fn is_empty_warnings(warnings: &Value) -> bool {
    let shown_empty = warnings
        .get("shown")
        .and_then(Value::as_array)
        .is_some_and(Vec::is_empty);
    let overflow_zero = warnings
        .get("overflow_count")
        .and_then(Value::as_u64)
        .unwrap_or(0)
        == 0;
    let siblings_empty = warnings
        .get("sibling_additions")
        .and_then(Value::as_array)
        .is_none_or(Vec::is_empty);
    let branch_empty = warnings
        .get("branch_additions")
        .and_then(Value::as_array)
        .is_none_or(Vec::is_empty);
    let reused_empty = warnings
        .get("sibling_additions_reused")
        .and_then(Value::as_u64)
        .unwrap_or(0)
        == 0;
    let overlaps_empty = warnings
        .get("in_flight_overlap")
        .and_then(Value::as_array)
        .is_none_or(Vec::is_empty);
    shown_empty && overflow_zero && siblings_empty && branch_empty && reused_empty && overlaps_empty
}

/// A `tools/call` reply envelope (`ToolResponse` JSON as the single text content item).
fn tool_reply(id: Value, ok: bool, warnings: Value, result: Value) -> Value {
    let mut response = Map::new();
    response.insert("ok".into(), Value::Bool(ok));
    if !is_empty_warnings(&warnings) {
        response.insert("warnings".into(), warnings);
    }
    response.insert("result".into(), result);
    let text = serde_json::to_string(&Value::Object(response)).unwrap_or_default();
    let mut envelope = Map::new();
    envelope.insert("jsonrpc".into(), Value::from("2.0"));
    envelope.insert("id".into(), id);
    envelope.insert(
        "result".into(),
        json!({ "isError": !ok, "content": [{ "type": "text", "text": text }] }),
    );
    Value::Object(envelope)
}

/// Empty `WarningDelivery`.
fn no_warnings() -> Value {
    json!({ "shown": [], "overflow_count": 0 })
}

/// Merge `extra` into the `result` object of a successful tool reply.
fn with_result_fields(reply: Value, extra: Map<String, Value>) -> Value {
    let Some(mut response) = tool_response(&reply) else {
        return reply;
    };
    if let Some(Value::Object(result)) = response.get_mut("result") {
        result.extend(extra);
    }
    let ok = response.get("ok").and_then(Value::as_bool).unwrap_or(false);
    let id = reply.get("id").cloned().unwrap_or(Value::Null);
    let warnings = response
        .get("warnings")
        .cloned()
        .unwrap_or_else(no_warnings);
    let result = response.get("result").cloned().unwrap_or(Value::Null);
    tool_reply(id, ok, warnings, result)
}

/// `true` when `reply` is a successful tool call.
fn tool_ok(reply: &Value) -> bool {
    tool_response(reply)
        .and_then(|r| r.get("ok").and_then(Value::as_bool))
        .unwrap_or(false)
}

/// Error result of a refused commit whose tx stays open (mirrors `sace-mcp`'s shape).
fn commit_failure(tx_id: u64, message: &str, conflict: bool, extra: Map<String, Value>) -> Value {
    let mut result = Map::new();
    result.insert("error".into(), Value::from(message));
    result.insert("tx_id".into(), json!(tx_id));
    result.insert("tx_alive".into(), Value::Bool(true));
    result.insert("conflict".into(), Value::Bool(conflict));
    result.extend(extra);
    Value::Object(result)
}

fn is_conflict(e: &CommitError) -> bool {
    matches!(
        e,
        CommitError::WriteConflict(_)
            | CommitError::ContainerConflict(_)
            | CommitError::ScopeCollision { .. }
            | CommitError::RetriesExhausted { .. }
    )
}

fn phase2_path_name(path: Phase2Path) -> &'static str {
    match path {
        Phase2Path::FastForward => "fast_forward",
        Phase2Path::Orthogonal => "orthogonal",
        Phase2Path::Revalidated => "revalidated",
    }
}

fn tx_busy_error(id: Value, tx_id: u64) -> Value {
    rpc_error(
        id,
        rpc_code::TX_BUSY,
        format!(
            "tx {tx_id} is committing (or has a staging call in flight); retry once that call \
             finishes"
        ),
    )
}

/// The compiler pool's `429` backpressure refusal of a call on `tx_id` (the tx stays open).
fn overloaded_error(id: Value, tx_id: u64, retry_after_secs: u64) -> Value {
    let mut err = rpc_error(
        id,
        rpc_code::OVERLOADED,
        format!("compiler pool overloaded: retry after {retry_after_secs}s"),
    );
    if let Some(obj) = err.get_mut("error").and_then(Value::as_object_mut) {
        obj.insert(
            "data".into(),
            json!({
                "retry_after_secs": retry_after_secs,
                "tx_id": tx_id,
                "tx_alive": true,
                "http_status": 429,
            }),
        );
    }
    err
}

/// The reply to a tx call the compiler pool refused or failed (`Overloaded` -> `429`).
fn pool_error_reply(id: Value, tx_id: u64, e: &CompilerPoolError) -> Value {
    match e {
        CompilerPoolError::Overloaded { retry_after_secs } => {
            overloaded_error(id, tx_id, *retry_after_secs)
        }
        other => tool_reply(
            id,
            false,
            no_warnings(),
            json!({ "error": other.to_string(), "tx_id": tx_id }),
        ),
    }
}

/// `McpServer::handle_jsonrpc`'s own `arguments` default.
fn call_arguments(msg: &Value) -> Value {
    msg.pointer("/params/arguments")
        .cloned()
        .unwrap_or_else(|| json!({}))
}

fn lease_expired_error(id: Value, tx_id: u64, link: &LeaseLink, expired_at: Option<u64>) -> Value {
    let mut err = rpc_error(
        id,
        rpc_code::LEASE_EXPIRED,
        format!(
            "tx {tx_id} lease expired (durable tx {}): the transaction is gone; begin_tx again",
            link.durable_tx_id
        ),
    );
    if let Some(obj) = err.get_mut("error").and_then(Value::as_object_mut) {
        obj.insert(
            "data".into(),
            json!({
                "tx_id": tx_id,
                "durable_tx_id": link.durable_tx_id,
                "lease_expires_at_ms": expired_at,
                "http_status": 410,
            }),
        );
    }
    err
}

/// `true` when `call` takes the pooled read path: a [`ToolDescriptor::pooled_read`] call whose `tx_id` is
/// absent or `null`. Any other `tx_id` (even a malformed one) stays on the stateful path, which
/// owns tx-scoped reads and their errors.
fn is_pooled_read(call: &ToolCall<'_>) -> bool {
    descriptor(call.tool).pooled_read() && call.args.get("tx_id").is_none_or(Value::is_null)
}

/// The `tools/call` envelope [`McpServer::handle_jsonrpc`] builds around `response`, byte for
/// byte (the `ToolResponse` text keeps its `ok`, `warnings`, `result` field order).
fn detached_reply(id: &Value, response: &ToolResponse) -> Value {
    let text = serde_json::to_string(response).unwrap_or_default();
    json!({
        "jsonrpc": "2.0",
        "id": id,
        "result": { "isError": !response.ok, "content": [{ "type": "text", "text": text }] },
    })
}

impl RepoHandle {
    /// Run `counted` and move this handle's in-flight tx count by the engine's open-tx delta:
    /// open MCP txs pin the handle against LRU eviction until they commit or abort.
    fn apply_counts(&self, (reply, before, after): Counted) -> Option<Value> {
        for _ in before..after {
            self.tx_opened();
        }
        for _ in after..before {
            self.tx_closed();
        }
        reply
    }

    fn raw_jsonrpc(&self, session_key: &str, msg: &Value) -> Option<Value> {
        let counted = self
            .mcp()
            .dispatch_runtime_rpc(self.adapter().as_ref(), session_key, msg);
        self.apply_counts(counted)
    }

    /// Close engine tx `tx_id` (drop it, release its GC pin) through the counted path.
    fn engine_abort(&self, session_key: &str, tx_id: u64) -> Option<Value> {
        let abort = json!({
            "jsonrpc": "2.0",
            "id": 0,
            "method": "tools/call",
            "params": { "name": "abort", "arguments": { "tx_id": tx_id } },
        });
        self.raw_jsonrpc(session_key, &abort)
    }

    /// Check `tx_id`'s durable lease and renew it on activity (`Err` = the JSON-RPC refusal).
    /// Unlinked txs pass. While more than half of the lease remains (by the injected clock and
    /// the last known deadline) nothing is written; past half-life one atomic `SQLite` heartbeat
    /// both re-checks liveness and extends it. That bounds lease writes to ~2 per lease period
    /// per tx instead of one per tool call (1,000+ agents share each repo's WAL writer).
    /// A row deleted out of band (REST `DELETE`) is noticed at the next renewal, and the
    /// reaper tears its engine tx down within one tick.
    fn lease_check(&self, id: &Value, tx_id: u64) -> Result<(), Value> {
        let Some((link, deadline)) = self.mcp().lease_entry(tx_id) else {
            return Ok(());
        };
        let now = self.mcp().clock.now_ms();
        if deadline > now && deadline - now > link.lease_ms / 2 {
            return Ok(());
        }
        match self
            .tx_store()
            .heartbeat(&link.durable_tx_id, &link.agent_id, link.lease_ms)
        {
            Ok(meta) => {
                self.mcp().renewed_lease(tx_id, meta.lease_expires_at_ms);
                Ok(())
            }
            Err(TxStoreError::LeaseExpired {
                lease_expires_at_ms,
                ..
            }) => {
                // Durable tombstone: the tx answers 410 even after a restart.
                self.close_binding(tx_id, McpTxState::Expired);
                Err(lease_expired_error(
                    id.clone(),
                    tx_id,
                    &link,
                    Some(lease_expires_at_ms),
                ))
            }
            // Reaped, or aborted over REST: the tx is gone even if the reaper has not yet
            // torn down the engine side.
            Err(TxStoreError::NotFound(_)) => {
                self.close_binding(tx_id, McpTxState::Expired);
                Err(lease_expired_error(id.clone(), tx_id, &link, None))
            }
            Err(e) => Err(rpc_error(
                id.clone(),
                rpc_code::INTERNAL_ERROR,
                format!("lease check for tx {tx_id} failed: {e}"),
            )),
        }
    }

    /// `begin_tx`: open the engine tx, then its durable lease (fail closed: no lease, no tx).
    fn mcp_begin_tx(&self, session_key: &str, msg: &Value, call: &ToolCall<'_>) -> Option<Value> {
        let lease_ms = match call.args.get("lease_ms") {
            None | Some(Value::Null) => self.mcp().default_lease_ms,
            Some(v) => match v.as_u64() {
                Some(ms) if (1..=MAX_LEASE_MS).contains(&ms) => ms,
                _ => {
                    return Some(rpc_error(
                        call.id.clone(),
                        rpc_code::INVALID_PARAMS,
                        format!("`lease_ms` must be an integer in 1..={MAX_LEASE_MS}"),
                    ));
                }
            },
        };
        // Model 20 `invNoTxIdReuse`: the id comes from the repo's crash-durable SQLite sequence
        // (never reset by a restart) and the engine opens exactly that id.
        let reserved = match self.tx_store().store().allocate_mcp_tx_id() {
            Ok(id) => id,
            Err(e) => {
                return Some(rpc_error(
                    call.id.clone(),
                    rpc_code::INTERNAL_ERROR,
                    format!("could not allocate a durable tx id: {e}"),
                ));
            }
        };
        let counted = self.mcp().begin_with_id(
            self.adapter().as_ref(),
            session_key,
            msg,
            reserved,
            call.policy_scope(),
        );
        let reply = self.apply_counts(counted)?;
        let Some(tx_id) = tool_response(&reply)
            .filter(|r| r.get("ok").and_then(Value::as_bool) == Some(true))
            .and_then(|r| r.get("result")?.get("tx_id")?.as_u64())
        else {
            return Some(reply);
        };
        if tx_id != reserved {
            let _closed = self.engine_abort(session_key, tx_id);
            return Some(rpc_error(
                call.id.clone(),
                rpc_code::INTERNAL_ERROR,
                format!("engine opened tx {tx_id} instead of durable id {reserved}"),
            ));
        }
        let Some(tx) = self.mcp().tx_snapshot(tx_id) else {
            return Some(reply);
        };
        let tx_store = self.tx_store();
        let meta = match tx_store.begin_tx(&tx.agent_id, &tx.base_snapshot_id, lease_ms) {
            Ok(meta) => meta,
            Err(e) => {
                let _closed = self.engine_abort(session_key, tx_id);
                return Some(rpc_error(
                    call.id.clone(),
                    rpc_code::INTERNAL_ERROR,
                    format!("could not open a durable lease for tx {tx_id}: {e}"),
                ));
            }
        };
        // Durable tx metadata for operators / crash forensics (best effort: the lease itself
        // is already durable and pinned).
        let _saved = tx_store.save_staged(
            &meta.tx_id,
            meta.tx_version,
            &json!({
                "kind": "mcp",
                "repo_id": self.repo_id(),
                "engine_tx_id": tx_id,
                "base_commit": tx.base_commit,
                "target_ref": tx.target_ref,
                "display_sub_agent": call.args.get("display_sub_agent").and_then(Value::as_str),
            }),
        );
        // Bind the id to (agent, session) with its staged state BEFORE acknowledging it.
        if let Err(e) = self.bind_mcp_tx(&tx, session_key, &meta.tx_id, lease_ms) {
            let _closed = self.engine_abort(session_key, tx_id);
            let _released = tx_store.abort_tx(&meta.tx_id, &tx.agent_id);
            return Some(rpc_error(
                call.id.clone(),
                rpc_code::INTERNAL_ERROR,
                format!("could not persist tx {tx_id}: {e}"),
            ));
        }
        self.mcp().link_lease(
            tx_id,
            LeaseLink {
                durable_tx_id: meta.tx_id.clone(),
                agent_id: tx.agent_id.clone(),
                lease_ms,
            },
            meta.lease_expires_at_ms,
        );
        let mut extra = Map::new();
        extra.insert(
            "lease".into(),
            json!({
                "durable_tx_id": meta.tx_id,
                "lease_ms": lease_ms,
                "lease_expires_at_ms": meta.lease_expires_at_ms,
            }),
        );
        let presence = presence::tx_presence(
            &tx,
            session_key,
            call.args.get("intent").and_then(Value::as_str),
            BTreeSet::new(),
        );
        let siblings = {
            let mut inner = self.mcp().lock();
            if inner.server.commit_engine().active_tx(tx_id).is_some() {
                inner.presence.insert(tx_id, presence);
            }
            presence::active_sibling_summaries(&inner, tx_id)
        };
        if !siblings.is_empty() {
            extra.insert("active_siblings".into(), json!(siblings));
        }
        Some(with_result_fields(reply, extra))
    }

    /// `abort`: close the engine tx, then delete its durable lease row (and pin).
    fn mcp_abort(
        &self,
        session_key: &str,
        msg: &Value,
        call: &ToolCall<'_>,
        tx_id: u64,
    ) -> Option<Value> {
        let reply =
            match self
                .mcp()
                .handle_abort_jsonrpc(self.adapter().as_ref(), session_key, msg, tx_id)
            {
                Ok(counted) => self.apply_counts(counted),
                Err(TxBusy) => return Some(tx_busy_error(call.id.clone(), tx_id)),
            };
        if let Some(link) = self.mcp().unlink_lease(tx_id) {
            match self
                .tx_store()
                .abort_tx(&link.durable_tx_id, &link.agent_id)
            {
                Ok(_) | Err(TxStoreError::NotFound(_)) => {}
                Err(e) => eprintln!(
                    "sace-server: repo `{}`: releasing lease {} of aborted tx {tx_id} failed \
                     (the reaper will retry): {e}",
                    self.repo_id(),
                    link.durable_tx_id
                ),
            }
        }
        if reply.as_ref().is_some_and(tool_ok) {
            self.close_binding(tx_id, McpTxState::Aborted);
        }
        reply
    }

    /// `commit`: lease check, then the two-phase commit (legacy in-lock commit outside a Tokio
    /// runtime). On success both the engine tx and the durable lease are closed and unpinned.
    fn mcp_commit(
        &self,
        session_key: &str,
        msg: &Value,
        call: &ToolCall<'_>,
        tx_id: u64,
    ) -> Option<Value> {
        self.mcp_commit_with_reads(session_key, msg, call, tx_id, None)
    }

    fn mcp_commit_with_reads(
        &self,
        session_key: &str,
        msg: &Value,
        call: &ToolCall<'_>,
        tx_id: u64,
        reads: Option<&sace_mcp::apply_edits::ApplyReadSet>,
    ) -> Option<Value> {
        let (guard, tx) = match self.mcp().begin_commit(tx_id) {
            Ok(started) => started,
            Err(TxBusy) => return Some(tx_busy_error(call.id.clone(), tx_id)),
        };
        if let Err(refusal) = self.lease_check(&call.id, tx_id) {
            return Some(refusal);
        }
        let queued_test = match tx
            .as_ref()
            .map(|tx| {
                self.test_queue().commit_gate(
                    tx_id,
                    &sace_model::content_hash(tx),
                    &tx.base_snapshot_id,
                )
            })
            .transpose()
        {
            Ok(pass) => pass.flatten(),
            Err(refusal) => {
                return Some(tool_reply(call.id.clone(), false, no_warnings(), refusal));
            }
        };
        // Durable commit intent: a crash from here on leaves the tx `Committing`, which recovery
        // never re-opens (the commit may have landed): at most one commit per tx.
        let marked = match self
            .tx_store()
            .store()
            .mark_mcp_tx_committing(tx_id, self.durable_now_ms())
        {
            Ok(marked) => marked,
            Err(e) => {
                return Some(rpc_error(
                    call.id.clone(),
                    rpc_code::INTERNAL_ERROR,
                    format!("could not record the commit intent of tx {tx_id}: {e}"),
                ));
            }
        };
        let mcp = self.mcp();
        let runtime = tokio::runtime::Handle::try_current().ok().filter(|_| {
            reads.is_some()
                || queued_test.is_some()
                || (mcp.two_phase_max_symbols > 0 && !mcp.large_repo.load(Ordering::Relaxed))
        });
        let pooled = match (runtime, &tx) {
            (Some(runtime), Some(tx)) => {
                self.two_phase_commit(&runtime, session_key, call, tx, reads, queued_test.as_ref())
            }
            _ => None,
        };
        let reply = if let Some(reply) = pooled {
            Some(reply)
        } else if let Some(queued_tests::GatePass { job_id, .. }) = queued_test {
            Some(tool_reply(
                call.id.clone(),
                false,
                no_warnings(),
                json!({
                    "code":"test_gate_failed", "job_id":job_id, "tx_id":tx_id, "tx_alive":true,
                    "error":"This server cannot atomically guard the tested snapshot for this commit."
                }),
            ))
        } else {
            // Not an open tx (the engine reports it), a repo above `two_phase_max_symbols`, or
            // no runtime to drive the pool: the engine's own single-lock O(k) delta commit
            // (still atomic, still `tx_alive` on failure).
            let counted = {
                let mut inner = mcp.lock();
                mcp.run_locked_guarded(
                    &mut inner,
                    self.admitted_guard_adapter(),
                    session_key,
                    msg,
                    tx.as_ref().zip(reads),
                    call.policy_scope(),
                )
            };
            self.apply_counts(counted)
        };
        if reply.as_ref().is_some_and(tool_ok) {
            self.close_binding(tx_id, McpTxState::Committed);
        } else if marked
            && let Err(e) = self
                .tx_store()
                .store()
                .reopen_mcp_tx(tx_id, self.durable_now_ms())
        {
            eprintln!(
                "sace-server: repo `{}`: re-opening the durable binding of tx {tx_id} after a \
                 refused commit failed: {e}",
                self.repo_id()
            );
        }
        if reply.as_ref().is_some_and(tool_ok)
            && let Some(link) = self.mcp().unlink_lease(tx_id)
        {
            match self.tx_store().finish_committed_tx(&link.durable_tx_id) {
                Ok(_) | Err(TxStoreError::NotFound(_)) => {}
                Err(e) => eprintln!(
                    "sace-server: repo `{}`: releasing lease {} of committed tx {tx_id} failed \
                     (the reaper will retry): {e}",
                    self.repo_id(),
                    link.durable_tx_id
                ),
            }
        }
        drop(guard);
        reply
    }

    fn two_phase_commit(
        &self,
        runtime: &tokio::runtime::Handle,
        session_key: &str,
        call: &ToolCall<'_>,
        tx: &TxHandle,
        reads: Option<&sace_mcp::apply_edits::ApplyReadSet>,
        queued_test: Option<&queued_tests::GatePass>,
    ) -> Option<Value> {
        let tx_id = tx.tx_id;
        let meta = CommitMeta {
            message: call
                .args
                .get("message")
                .and_then(Value::as_str)
                .map(ToString::to_string),
            timestamp_ms: Some(self.mcp().clock.now_ms()),
        };
        let id = call.id.clone();
        let committer = self.mcp().committer();
        let preconditions = CommitPreconditions {
            required_tested_snapshot: queued_test.map(|pass| pass.tested_snapshot.clone()),
        };
        let outcome = committer.two_phase_commit_scoped(
            runtime,
            tx,
            &meta,
            reads,
            (&call.policy_scope(), &self.entry()),
            &preconditions,
        );
        Some(match outcome {
            Ok(CommitOutcome::TooLarge { .. }) => {
                self.mcp().large_repo.store(true, Ordering::Relaxed);
                return None;
            }
            Ok(CommitOutcome::Committed {
                commit,
                path,
                phase1_runs,
            }) => {
                // Close the engine tx (drops it, releases its GC pin) through `McpServer`; its
                // reply carries this session's piggybacked stale-contract warnings.
                // `sibling_additions` (#184) never report this session's own new symbols.
                let store: &dyn sace_engine::ObjectStore = self.store().as_ref();
                self.mcp()
                    .cursor_slot(session_key)
                    .lock()
                    .unwrap_or_else(PoisonError::into_inner)
                    .note_own_writes(store, &commit.snapshot_id, &commit.written_symbols);
                let closed = self.engine_abort(session_key, tx_id);
                let warnings = closed
                    .as_ref()
                    .and_then(tool_response)
                    .and_then(|r| r.get("warnings").cloned())
                    .unwrap_or_else(no_warnings);
                let mut result = serde_json::to_value(&commit).unwrap_or(Value::Null);
                if let Some(obj) = result.as_object_mut() {
                    obj.insert(
                        "two_phase".into(),
                        json!({ "path": phase2_path_name(path), "phase1_runs": phase1_runs }),
                    );
                }
                tool_reply(id, true, warnings, result)
            }
            Ok(CommitOutcome::ReadConflict(conflict)) => {
                let is_write = conflict.code == "WriteConflict";
                let symbols = conflict.conflicting_symbols.clone();
                let mut result = conflict.into_result();
                if is_write
                    && let Some(hot) = self.record_hot_symbol_conflicts(
                        session_key,
                        &tx.target_ref,
                        &tx.base_snapshot_id,
                        &symbols,
                    )
                    && let Some(obj) = result.as_object_mut()
                {
                    obj.insert("hot_symbol".into(), hot);
                }
                tool_reply(id, false, no_warnings(), result)
            }
            Ok(CommitOutcome::PreconditionFailed(PreconditionFailed::TestedSnapshotMoved {
                tested_snapshot,
                head_snapshot,
                head_commit,
            })) => {
                // Checked under the commit lock (Model `test_gate.qnt`): the branch moved since
                // the passing queued test, so landing would ship an untested merge.
                let mut extra = Map::new();
                extra.insert("code".into(), Value::from("test_stale"));
                if let Some(pass) = queued_test {
                    extra.insert("job_id".into(), Value::from(pass.job_id.as_str()));
                }
                extra.insert("tested_snapshot".into(), Value::from(tested_snapshot));
                extra.insert("head_snapshot".into(), Value::from(head_snapshot));
                extra.insert("head_commit".into(), Value::from(head_commit));
                extra.insert("needs_rebase".into(), Value::Bool(true));
                tool_reply(
                    id,
                    false,
                    no_warnings(),
                    commit_failure(
                        tx_id,
                        "the branch moved since the passing queued test; rebase_tx, re-run the \
                         test and retry commit",
                        true,
                        extra,
                    ),
                )
            }
            Ok(CommitOutcome::ConfigRefused(issues)) => {
                // Checked under the writer lock (#142): nothing landed, the tx stays open.
                let mut extra = Map::new();
                extra.insert("config_issues".into(), json!(issues));
                let message = sace_mcp::repo_config::commit_refusal(&issues);
                tool_reply(
                    id,
                    false,
                    no_warnings(),
                    commit_failure(tx_id, &message, false, extra),
                )
            }
            Ok(CommitOutcome::Rejected(CommitError::PolicyDenied(violation))) => tool_reply(
                id,
                false,
                no_warnings(),
                json!({
                    "error": violation.to_string(),
                    "policy_violation": violation,
                    "tx_alive": true,
                    "tx_id": tx_id,
                }),
            ),
            Ok(CommitOutcome::Rejected(e)) => {
                let mut extra = Map::new();
                if let CommitError::ValidationFailed(diags) = &e {
                    extra.insert("diagnostics".into(), json!(diags));
                }
                if let CommitError::WriteConflict(symbols) = &e
                    && let Some(hot) = self.record_hot_symbol_conflicts(
                        session_key,
                        &tx.target_ref,
                        &tx.base_snapshot_id,
                        symbols,
                    )
                {
                    extra.insert("hot_symbol".into(), hot);
                }
                let failure = commit_failure(tx_id, &e.to_string(), is_conflict(&e), extra);
                tool_reply(id, false, no_warnings(), failure)
            }
            Ok(CommitOutcome::NeedsRebase {
                head_commit,
                conflicting_symbols,
                conflicting_containers,
                reason,
            }) => {
                let mut extra = Map::new();
                if reads.is_some()
                    && !conflicting_symbols.is_empty()
                    && let Ok(conflict) = sace_mcp::apply_edits::ApplyConflict::write(
                        self.store().as_ref(),
                        &tx.target_ref,
                        conflicting_symbols.clone(),
                    )
                    && let Value::Object(fields) = conflict.into_result()
                {
                    extra.extend(fields);
                }
                if !conflicting_symbols.is_empty()
                    && let Some(hot) = self.record_hot_symbol_conflicts(
                        session_key,
                        &tx.target_ref,
                        &tx.base_snapshot_id,
                        &conflicting_symbols,
                    )
                {
                    extra.insert("hot_symbol".into(), hot);
                }
                if let Some(pass) = queued_test {
                    extra.insert("code".into(), Value::from("test_stale"));
                    extra.insert("job_id".into(), Value::from(pass.job_id.as_str()));
                }
                extra.insert("needs_rebase".into(), Value::Bool(true));
                extra.insert("head_commit".into(), Value::from(head_commit));
                extra.insert("conflicting_symbols".into(), json!(conflicting_symbols));
                extra.insert(
                    "conflicting_containers".into(),
                    json!(conflicting_containers),
                );
                let message = format!("commit conflict: {reason}; rebase_tx and retry commit");
                tool_reply(
                    id,
                    false,
                    no_warnings(),
                    commit_failure(tx_id, &message, true, extra),
                )
            }
            Err(CompilerPoolError::Overloaded { retry_after_secs }) => {
                overloaded_error(id, tx_id, retry_after_secs)
            }
            Err(e) => tool_reply(
                id,
                false,
                no_warnings(),
                commit_failure(tx_id, &e.to_string(), false, Map::new()),
            ),
        })
    }

    /// The durable lease of open MCP tx `tx_id`, if any.
    pub fn mcp_lease(&self, tx_id: u64) -> Option<LeaseLink> {
        self.mcp().lease_of(tx_id)
    }

    /// One lease-reaper pass over this repo: reap expired durable leases (releasing their pins,
    /// pruning stale idempotency records) AND abort + unpin the in-memory MCP engine tx of every
    /// lease whose row is gone — reaped now, by an earlier pass / `spawn_reaper_task`, or deleted
    /// over REST. Txs mid-commit are left to their commit and retried next tick.
    pub fn reaper_tick(&self) -> Result<ReaperTick, TxStoreError> {
        // Links first: a link is only ever inserted AFTER its row exists, so every link in this
        // snapshot whose row is missing from the listing below really lost its lease.
        let links = self.mcp().leases_snapshot();
        let reaped = self.tx_store().maintenance_pass_ids()?;
        let live: BTreeSet<String> = self
            .tx_store()
            .list_active(None)?
            .into_iter()
            .map(|meta| meta.tx_id)
            .collect();
        let mut tick = ReaperTick {
            leases_reaped: reaped.len(),
            mcp_txs_aborted: 0,
            live_leases: live.len(),
        };
        for (tx_id, link) in links {
            if live.contains(&link.durable_tx_id) {
                continue;
            }
            let abort = json!({
                "jsonrpc": "2.0",
                "id": 0,
                "method": "tools/call",
                "params": { "name": "abort", "arguments": { "tx_id": tx_id } },
            });
            // Busy = mid-commit: left to that commit, retried next tick. A detached staging
            // call in flight does not hold it back: that call then lands nothing.
            if let Ok(counted) = self.mcp().handle_abort_jsonrpc(
                self.adapter().as_ref(),
                INTERNAL_SESSION,
                &abort,
                tx_id,
            ) {
                let reply = self.apply_counts(counted);
                self.mcp().unlink_lease(tx_id);
                self.close_binding(tx_id, McpTxState::Expired);
                if reply.as_ref().is_some_and(tool_ok) {
                    tick.mcp_txs_aborted += 1;
                }
            }
        }
        Ok(tick)
    }
}

impl RepoHandle {
    /// Resolve and plan `run_tests` under the runtime's locks, then take a warm workspace slot
    /// and execute with the server and store locks released.
    fn mcp_run_tests(&self, session_key: &str, call: &ToolCall<'_>) -> Value {
        let Some(_target_reservation) = self.mcp().reserve_test_target() else {
            return tool_reply(
                call.id.clone(),
                false,
                no_warnings(),
                json!({ "error": "server is shutting down" }),
            );
        };
        let pending = match self.mcp().begin_run_tests(
            self.adapter().as_ref(),
            session_key,
            call.args,
            call.tx_id,
        ) {
            Ok(pending) => pending,
            Err(TxBusy) => return tx_busy_error(call.id.clone(), call.tx_id.unwrap_or_default()),
        };
        let is_cargo = planned_run_is_cargo(&pending);
        let slot = self.mcp().test_slot(self.repo_id(), is_cargo);
        if let Some(tx_id) = call.tx_id
            && let Err(refusal) = self.lease_check(&call.id, tx_id)
        {
            return refusal;
        }

        let response = finish_warm_test(self, pending, &slot);
        let warnings = serde_json::to_value(&response.warnings).unwrap_or_else(|_| no_warnings());
        tool_reply(call.id.clone(), response.ok, warnings, response.result)
    }

    /// `preview_tx`: lease check, then [`sace_mcp::tx_preview::preview_tx_report`] on a CLONE of
    /// the engine tx, run on a compiler-pool worker ([`CompilerPool::run_preview_blocking`],
    /// with the commit's queue backpressure: `OVERLOADED` / HTTP `429` beyond
    /// `max_queue_depth`) over the repo's pooled read connections, holding NO server or writer
    /// store lock: its Phase 1 may type-check for seconds, like a commit's pooled Phase 1.
    /// Outside a Tokio runtime it runs on the guard adapter instead. A tx that is not open is
    /// answered by the engine (its usual `tx not found` error).
    fn mcp_preview_tx(
        &self,
        session_key: &str,
        msg: &Value,
        call: &ToolCall<'_>,
        tx_id: u64,
    ) -> Option<Value> {
        if let Err(refusal) = self.lease_check(&call.id, tx_id) {
            return Some(refusal);
        }
        let Some(tx) = self.mcp().tx_snapshot(tx_id) else {
            return self.locked_tx_call(session_key, msg, call, tx_id);
        };
        let store: &dyn sace_engine::ObjectStore = self.store().as_ref();
        let report = match tokio::runtime::Handle::try_current() {
            Ok(runtime) => match self
                .compiler_pool()
                .run_preview_blocking(&runtime, store, &tx)
            {
                Ok(report) => report,
                Err(e) => return Some(pool_error_reply(call.id.clone(), tx_id, &e)),
            },
            Err(_) => {
                sace_mcp::tx_preview::preview_tx_report(store, self.admitted_guard_adapter(), &tx)
            }
        };
        Some(tool_reply(call.id.clone(), true, no_warnings(), report))
    }

    /// A tx-scoped call on the stateful path: the whole call under the server lock and the
    /// writer connection, refused ([`TxBusy`]) while the tx commits or stages.
    fn locked_tx_call(
        &self,
        session_key: &str,
        msg: &Value,
        call: &ToolCall<'_>,
        tx_id: u64,
    ) -> Option<Value> {
        let adapter = self.adapter().as_ref();
        let ran = if descriptor(call.tool).tx_detached_read() {
            self.mcp()
                .handle_tx_jsonrpc(adapter, session_key, msg, tx_id)
        } else {
            // A call that may stage: its result is persisted before it is acknowledged.
            self.mcp().handle_tx_jsonrpc_durable(
                adapter,
                session_key,
                msg,
                tx_id,
                call.policy_scope(),
                &|tx| self.persist_staged(tx),
            )
        };
        match ran {
            Ok(counted) => self.apply_counts(counted),
            Err(TxBusy) => Some(tx_busy_error(call.id.clone(), tx_id)),
        }
    }

    /// Run `tool` on a pooled reader holding a detached COPY of open tx `tx`, over the repo's
    /// pooled read connections (`PooledReads`: writes refused), with no runtime lock and no
    /// writer connection held. Returns the response (no warnings yet), the symbols it returned
    /// and the tx copy as the call left it. The reader gives the copy back before it is
    /// pooled again (a panicking call drops the reader instead).
    fn run_on_tx_copy(
        &self,
        adapter: &dyn LanguageAdapter,
        tool: &str,
        args: &Value,
        tx: TxHandle,
        scope: sace_model::policy::CallerPolicyScope,
    ) -> (
        ToolResponse,
        BTreeSet<String>,
        Option<TxHandle>,
        Option<sace_mcp::apply_edits::SessionCursor>,
    ) {
        let tx_id = tx.tx_id;
        let mcp = self.mcp();
        let mut reader = mcp.checkout_reader();
        reader.set_caller_policy_scope(scope);
        reader.adopt_detached_tx(tx);
        let store: &dyn sace_engine::ObjectStore = self.store().as_ref();
        let (response, reads, observed) = reader.handle_detached_read_with_observations(
            &mut pooled_reads::PooledReads(store),
            adapter,
            tool,
            args,
        );
        let copy = reader.release_detached_tx(tx_id);
        mcp.return_reader(reader);
        (response, reads, copy, observed)
    }

    /// Attach `session_key`'s piggybacked stale-contract warnings to `response` (only this step
    /// locks the session's cursor slot) and build the `tools/call` reply.
    fn reply_with_session_warnings(
        &self,
        session_key: &str,
        call: &ToolCall<'_>,
        args: &Value,
        mut response: ToolResponse,
        reads: &BTreeSet<String>,
        observed: Option<sace_mcp::apply_edits::SessionCursor>,
    ) -> Value {
        let store: &dyn sace_engine::ObjectStore = self.store().as_ref();
        let slot = self.mcp().cursor_slot(session_key);
        let mut cursor = slot.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(observed) = observed {
            cursor.merge_observations(observed);
        }
        let mut warnings =
            McpServer::piggyback_warnings(store, self.adapter().as_ref(), &mut cursor, args, reads);
        warnings.in_flight_overlap = response.warnings.in_flight_overlap;
        response.warnings = warnings;
        drop(cursor);
        detached_reply(&call.id, &response)
    }

    /// A [`ToolDescriptor::tx_detached_read`] call with a `tx_id`: clone the tx under a microsecond server lock
    /// (refused while it commits), then read on a pooled reader holding that copy
    /// ([`Self::run_on_tx_copy`]). It never waits for `begin_tx`, `abort`, another agent's
    /// staging call or a commit's Phase 1. A tx that is not open is answered by the engine.
    fn mcp_tx_read(
        &self,
        session_key: &str,
        msg: &Value,
        call: &ToolCall<'_>,
        tx_id: u64,
    ) -> Option<Value> {
        let tx = match self.mcp().detach_tx(tx_id, false) {
            Ok(Some((tx, _))) => tx,
            Ok(None) => return self.locked_tx_call(session_key, msg, call, tx_id),
            Err(TxBusy) => return Some(tx_busy_error(call.id.clone(), tx_id)),
        };
        let args = call_arguments(msg);
        let (response, reads, _, observed) = self.run_on_tx_copy(
            self.adapter().as_ref(),
            call.tool,
            &args,
            tx,
            call.policy_scope(),
        );
        Some(self.reply_with_session_warnings(session_key, call, &args, response, &reads, observed))
    }

    /// A [`ToolDescriptor::tx_detached_stage`] call with a `tx_id`, in three phases (issue #64):
    ///
    /// 1. microsecond server lock: refuse the tx if it commits or already stages ([`TxBusy`]),
    ///    mark it mutating and clone it;
    /// 2. NO runtime lock, NO writer connection: run the call on a pooled reader holding the
    ///    copy, with the parse / analysis on the repo's dedicated fast AST staging adapter
    ///    ([`RepoHandle::fast_adapter`], issue #100), never on a compiler-pool worker: AST staging
    ///    is never queued behind (or refused `OVERLOADED` because of) slow validations;
    /// 3. microsecond server lock: install the staged copy over the STILL OPEN tx and clear the
    ///    mark together ([`StageGuard::land`]). A tx aborted or reaped meanwhile stages nothing
    ///    and the call reports `tx not found`.
    ///
    /// Different txs therefore stage in parallel, and `begin_tx`, `abort` and reads never wait
    /// for another agent's slow adapter call; the same tx is staged by one call at a time.
    fn mcp_tx_stage(
        &self,
        session_key: &str,
        msg: &Value,
        call: &ToolCall<'_>,
        tx_id: u64,
    ) -> Option<Value> {
        let (tx, guard) = match self.mcp().detach_tx(tx_id, true) {
            Ok(Some((tx, Some(guard)))) => (tx, guard),
            Ok(_) => return self.locked_tx_call(session_key, msg, call, tx_id),
            Err(TxBusy) => return Some(tx_busy_error(call.id.clone(), tx_id)),
        };
        let args = call_arguments(msg);
        // Parse and analysis stay on the dedicated fast adapter. Tools such as write_file
        // that also validate reserve compiler budget only at the adapter's validation boundary.
        let (mut response, reads, staged, observed) = self.run_on_tx_copy(
            self.fast_adapter().as_ref(),
            call.tool,
            &args,
            tx,
            call.policy_scope(),
        );
        // Persist BEFORE landing, while the tx is still marked mutating (no other staging call
        // or commit can interleave): an acknowledged stage is always durable.
        if response.ok
            && let Some(copy) = &staged
            && let Err(e) = self.persist_staged(copy)
        {
            drop(guard);
            let refused = ToolResponse {
                ok: false,
                warnings: sace_engine::WarningDelivery::default(),
                result: json!({
                    "error": format!(
                        "tx {tx_id}: the staged change could not be persisted, so it was not \
                         applied: {e}"
                    ),
                }),
            };
            return Some(self.reply_with_session_warnings(
                session_key,
                call,
                &args,
                refused,
                &reads,
                observed,
            ));
        }
        let containers = staged
            .as_ref()
            .filter(|_| response.ok)
            .map(|tx| presence::staged_container_paths(self.store().as_ref(), tx));
        let requested = presence::staged_symbol_arguments(call.tool, &args);
        match guard.land(staged, containers, &requested) {
            Ok(overlaps) => response.warnings.in_flight_overlap = overlaps,
            Err(gone) => {
                response = ToolResponse {
                    ok: false,
                    warnings: sace_engine::WarningDelivery::default(),
                    result: json!({ "error": gone }),
                };
            }
        }
        Some(self.reply_with_session_warnings(session_key, call, &args, response, &reads, observed))
    }
}

impl RepoHandle {
    fn dispatch_jsonrpc(
        &self,
        session_key: &str,
        msg: &Value,
        claims: Option<&AgentClaims>,
        owned: Option<&Arc<Self>>,
    ) -> Option<Value> {
        let Some(mut call) = ToolCall::parse(msg) else {
            return self.raw_jsonrpc(session_key, msg);
        };
        call.claims = claims;
        if call.tool == "test_status" {
            return Some(queued_tests::status(self, session_key, &call));
        }
        let queue_tx = call.tx_id.filter(|_| {
            owned.is_some() && call.tool == "run_tests" && call.args["queue_on_busy"] == true
        });
        if call.tool == "apply_edits" {
            return Some(self.mcp_apply_edits(session_key, &call));
        }
        // Lane admission (issue #101, Model 27), held until this call returns: the reservation
        // is released on success, error, timeout, cancellation and an unwinding panic alike. A
        // heavy call on a tx renews its lease first, so an agent backing off on a `429` keeps
        // its tx; a refusal reserves nothing (`OVERLOADED` / HTTP `429` + `Retry-After`).
        let lane = crate::scheduler::tool_lane(call.tool, call.tx_id.is_some());
        if lane != crate::scheduler::JobLane::FastAst
            && let Some(tx_id) = call.tx_id
            && let Err(refusal) = self.lease_check(&call.id, tx_id)
        {
            return Some(refusal);
        }
        let class = crate::scheduler::run_tests_class(call.args, is_cargo_run(call.args));
        if call.tool == "commit"
            && let Some(tx_id) = call.tx_id
        {
            let queue = self.test_queue();
            let runtime = self.mcp();
            let inner = runtime.lock();
            if let Some(tx) = inner.server.commit_engine().active_tx(tx_id)
                && let Err(refusal) =
                    queue.commit_gate(tx_id, &sace_model::content_hash(tx), &tx.base_snapshot_id)
            {
                return Some(tool_reply(call.id.clone(), false, no_warnings(), refusal));
            }
        }
        if let Some(tx_id) = queue_tx {
            return Some(queued_tests::schedule(owned?, session_key, &call, tx_id));
        }
        let _permit = match self.mcp().admit_lane(lane, class) {
            Ok(permit) => permit,
            Err(refused) => {
                return Some(crate::scheduler::admission_rejected_reply(
                    call.id.clone(),
                    call.tx_id,
                    &refused,
                ));
            }
        };
        match (call.tool, call.tx_id) {
            ("begin_tx", _) => self.mcp_begin_tx(session_key, msg, &call),
            ("abort", Some(tx_id)) => self.mcp_abort(session_key, msg, &call, tx_id),
            ("commit", Some(tx_id)) => self.mcp_commit(session_key, msg, &call, tx_id),
            ("run_tests", None) if sace_mcp::runtime_trace::wants_runtime_edges(call.args) => {
                Some(self.mcp_run_tests_traced(&call))
            }
            ("run_tests", _) => Some(self.mcp_run_tests(session_key, &call)),
            _ if is_pooled_read(&call) => Some(self.mcp_pooled_read(session_key, msg, &call)),
            ("export_git", _) if call.args.get("tx_id").is_none_or(Value::is_null) => {
                Some(self.mcp_export_git(session_key, msg, &call))
            }
            ("export_pr" | "pull_from_git", None) => {
                let execute = || {
                    let entry = self.entry();
                    let bridge = self.mcp().git_bridge_strict(self.store().as_ref())?;
                    let mut host = crate::cli::git::RepoGitHost(self);
                    let agent = call.claims.map(|claims| claims.agent_id.as_str());
                    if call.tool == "pull_from_git" {
                        return sace_mcp::repo_config::run_hosted_pull(
                            &bridge,
                            &mut host,
                            self.adapter().as_ref(),
                            entry.repo_root.as_deref(),
                            call.args,
                            agent.unwrap_or("git-pull"),
                        );
                    }
                    let root = entry
                        .repo_root
                        .as_deref()
                        .ok_or("export_pr requires a configured repo root")?;
                    let params = call
                        .args
                        .as_object()
                        .cloned()
                        .ok_or("export_pr arguments must be an object")?;
                    McpServer::hosted_export_pr(
                        &mut host,
                        self.adapter().as_ref(),
                        root,
                        &bridge.export_target(),
                        params,
                        agent,
                    )
                };
                let response = match execute() {
                    Ok(result) => ToolResponse {
                        ok: true,
                        result,
                        warnings: sace_engine::WarningDelivery::default(),
                    },
                    Err(error) => ToolResponse {
                        ok: false,
                        result: json!({ "error": error }),
                        warnings: sace_engine::WarningDelivery::default(),
                    },
                };
                Some(self.reply_with_session_warnings(
                    session_key,
                    &call,
                    call.args,
                    response,
                    &BTreeSet::new(),
                    None,
                ))
            }
            ("preview_tx", Some(tx_id)) => self.mcp_preview_tx(session_key, msg, &call, tx_id),
            (tool, Some(tx_id)) => {
                if let Err(refusal) = self.lease_check(&call.id, tx_id) {
                    return Some(refusal);
                }
                if descriptor(tool).tx_detached_read() {
                    self.mcp_tx_read(session_key, msg, &call, tx_id)
                } else if descriptor(tool).tx_detached_stage() {
                    self.mcp_tx_stage(session_key, msg, &call, tx_id)
                } else {
                    self.locked_tx_call(session_key, msg, &call, tx_id)
                }
            }
            _ => {
                let mcp = self.mcp();
                let counted = mcp.run_locked_guarded(
                    &mut mcp.lock(),
                    self.adapter().as_ref(),
                    session_key,
                    msg,
                    None,
                    call.policy_scope(),
                );
                self.apply_counts(counted)
            }
        }
    }

    /// Compose the same durable begin, off-lock stage/test/commit and abort used by ordinary
    /// tools. Internal calls own their lane permits, so tests never hold a compiler permit.
    fn mcp_apply_edits(&self, session_key: &str, call: &ToolCall<'_>) -> Value {
        let args = match sace_mcp::apply_edits::ApplyEditArgs::parse(call.args) {
            Ok(args) => args,
            Err(error) => {
                return tool_reply(
                    call.id.clone(),
                    false,
                    no_warnings(),
                    json!({ "error": error, "tx_alive": false }),
                );
            }
        };
        let slot = self.mcp().cursor_slot(session_key);
        let reads = slot
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .read_set(&args);
        let message = |name: &str, args: &Value| {
            json!({
                "jsonrpc": "2.0",
                "id": call.id,
                "method": "tools/call",
                "params": { "name": name, "arguments": args },
            })
        };
        let run = |name: &str, args: Value| {
            self.dispatch_jsonrpc(session_key, &message(name, &args), call.claims, None)
                .unwrap_or_else(|| {
                    rpc_error(
                        call.id.clone(),
                        rpc_code::INTERNAL_ERROR,
                        format!("apply_edits: {name} returned no reply"),
                    )
                })
        };
        let opened = run("begin_tx", args.begin_params());
        let Some(tx_id) = tool_response(&opened)
            .filter(|response| response["ok"].as_bool() == Some(true))
            .and_then(|response| response["result"]["tx_id"].as_u64())
        else {
            return opened;
        };
        let staged = run("stage_batch", args.stage_params(tx_id));
        let stage = tool_response(&staged).unwrap_or(Value::Null);
        let overlaps = &stage["warnings"]["in_flight_overlap"];
        let finish_error = |reply: Value| {
            if !args.keep_tx_on_error {
                let abort_args = json!({ "tx_id": tx_id });
                let abort = ToolCall {
                    id: call.id.clone(),
                    tool: "abort",
                    args: &abort_args,
                    tx_id: Some(tx_id),
                    claims: call.claims,
                };
                let _closed =
                    self.mcp_abort(session_key, &message("abort", &abort_args), &abort, tx_id);
            }
            let alive = self.mcp().tx_snapshot(tx_id).is_some();
            let update = |fields: &mut Map<String, Value>| {
                fields.insert("tx_alive".into(), json!(alive));
                if alive {
                    fields.insert("tx_id".into(), json!(tx_id));
                } else {
                    fields.remove("tx_id");
                }
            };
            if let Some(mut response) = tool_response(&reply) {
                if let Some(result) = response["result"].as_object_mut() {
                    update(result);
                }
                return tool_reply(
                    call.id.clone(),
                    false,
                    presence::with_overlap_warnings(response["warnings"].clone(), overlaps),
                    response["result"].clone(),
                );
            }
            let mut reply = reply;
            if let Some(error) = reply["error"].as_object_mut() {
                let data = error.entry("data").or_insert_with(|| json!({}));
                if let Some(fields) = data.as_object_mut() {
                    update(fields);
                    if overlaps.is_array() {
                        fields.insert(
                            "warnings".into(),
                            presence::with_overlap_warnings(no_warnings(), overlaps),
                        );
                    }
                }
            }
            reply
        };
        if !tool_ok(&staged) {
            return finish_error(staged);
        }
        // Detect observations from before begin_tx even when those changes would also
        // fail compiler validation or an inline test. Phase 2 repeats the guard under lock.
        if let Some(tx) = self.mcp().tx_snapshot(tx_id) {
            let conflict = match reads.conflict(self.store().as_ref(), &tx) {
                Ok(Some(conflict)) => Some(conflict.into_result()),
                Ok(None) => None,
                Err(error) => Some(json!({ "error": error.to_string() })),
            };
            if let Some(conflict) = conflict {
                return finish_error(tool_reply(call.id.clone(), false, no_warnings(), conflict));
            }
        }
        let mut extra = Map::new();
        if let Some(test) = args.test_params(tx_id) {
            let reply = run("run_tests", test);
            let Some(response) = tool_response(&reply) else {
                return finish_error(reply);
            };
            if response["ok"].as_bool() != Some(true)
                || response["result"]["passed"].as_bool() != Some(true)
            {
                return finish_error(tool_reply(
                    call.id.clone(),
                    false,
                    response["warnings"].clone(),
                    json!({ "error": "inline test failed", "test": response["result"] }),
                ));
            }
            extra.insert("test".into(), response["result"].clone());
        }
        let commit_args = args.commit_params(tx_id);
        let class = crate::scheduler::run_tests_class(&commit_args, false);
        let commit = ToolCall {
            id: call.id.clone(),
            tool: "commit",
            args: &commit_args,
            tx_id: Some(tx_id),
            claims: call.claims,
        };
        let commit_staged = || {
            let _permit = match self
                .mcp()
                .admit_lane(crate::scheduler::JobLane::Compile, class)
            {
                Ok(permit) => permit,
                Err(refused) => {
                    return crate::scheduler::admission_rejected_reply(
                        call.id.clone(),
                        Some(tx_id),
                        &refused,
                    );
                }
            };
            self.mcp_commit_with_reads(
                session_key,
                &message("commit", &commit_args),
                &commit,
                tx_id,
                Some(&reads),
            )
            .unwrap_or_else(|| {
                rpc_error(
                    call.id.clone(),
                    rpc_code::INTERNAL_ERROR,
                    "apply_edits: commit returned no reply",
                )
            })
        };
        let mut result = commit_staged();
        let mut retries = 0usize;
        for _ in 0..3 {
            if tool_ok(&result) {
                break;
            }
            let Some(resp) = tool_response(&result) else {
                break;
            };
            if !sace_mcp::sgp::clean_base_drift(&resp["result"]) {
                break;
            }
            let rebased = run("rebase_tx", json!({ "tx_id": tx_id }));
            let Some(rebase_resp) = tool_response(&rebased) else {
                result = rebased;
                break;
            };
            if !tool_ok(&rebased) || sace_mcp::sgp::has_conflicts(&rebase_resp["result"]) {
                result = rebased;
                break;
            }
            if let Some(tx) = self.mcp().tx_snapshot(tx_id) {
                match reads.conflict(self.store().as_ref(), &tx) {
                    Ok(Some(conflict)) => {
                        result = tool_reply(
                            call.id.clone(),
                            false,
                            no_warnings(),
                            conflict.into_result(),
                        );
                        break;
                    }
                    Ok(None) => {}
                    Err(error) => {
                        result = tool_reply(
                            call.id.clone(),
                            false,
                            no_warnings(),
                            json!({ "error": error.to_string() }),
                        );
                        break;
                    }
                }
            }
            retries += 1;
            result = commit_staged();
        }
        if !tool_ok(&result) {
            return finish_error(result);
        }
        let two_phase_rebased = tool_response(&result)
            .and_then(|resp| {
                resp.pointer("/result/two_phase/path")
                    .and_then(Value::as_str)
                    .map(|p| matches!(p, "orthogonal" | "revalidated"))
            })
            .unwrap_or(false);
        if retries > 0 || two_phase_rebased {
            extra.insert("auto_rebased".into(), Value::Bool(true));
        }
        if retries > 0 {
            extra.insert("auto_rebase_retries".into(), json!(retries));
        }
        extra.insert("op_count".into(), stage["result"]["op_count"].clone());
        extra.insert(
            "advisory_diagnostics".into(),
            stage["result"]["advisory_diagnostics"].clone(),
        );
        let reply = with_result_fields(result, extra);
        let Some(response) = tool_response(&reply).filter(|_| overlaps.is_array()) else {
            return reply;
        };
        tool_reply(
            call.id.clone(),
            true,
            presence::with_overlap_warnings(response["warnings"].clone(), overlaps),
            response["result"].clone(),
        )
    }

    /// A tx-free [`ToolDescriptor::pooled_read`] call on an idle reader server over the repo's pooled
    /// read-only WAL connections ([`RepoHandle::store`], one read transaction per store call):
    /// it takes neither the runtime's server lock nor its writer connection, so reads of every
    /// session run in parallel with each other and with a slow write, `run_tests` or commit.
    /// Only the warnings step locks this session's cursor slot, so the reply (warnings
    /// included) is exactly the stateful path's.
    fn mcp_pooled_read(&self, session_key: &str, msg: &Value, call: &ToolCall<'_>) -> Value {
        self.mcp_pooled_read_then(session_key, msg, call, |_, _| {})
    }

    /// [`Self::mcp_pooled_read`] running `after` on the reader server and the response before
    /// the reader is returned and warnings are attached.
    fn mcp_pooled_read_then(
        &self,
        session_key: &str,
        msg: &Value,
        call: &ToolCall<'_>,
        after: impl FnOnce(&mut McpServer, &mut ToolResponse),
    ) -> Value {
        let args = call_arguments(msg);
        let store: &dyn sace_engine::ObjectStore = self.store().as_ref();
        let mcp = self.mcp();
        let mut reader = mcp.checkout_reader();
        reader.set_caller_policy_scope(call.policy_scope());
        let (mut response, reads, observed) = reader.handle_detached_read_with_observations(
            &mut pooled_reads::PooledReads(store),
            self.adapter().as_ref(),
            call.tool,
            &args,
        );
        after(&mut reader, &mut response);
        mcp.return_reader(reader);
        self.reply_with_session_warnings(session_key, call, &args, response, &reads, observed)
    }

    /// `export_git` (Admin) without a `tx_id`: store READS plus an adapter projection of a whole
    /// snapshot (or a surgical diff) and file writes under `out_dir`, the slowest adapter-bound
    /// call of all. It runs on the pooled read path, so no other MCP call of the repo waits for
    /// it, and only other exports of the repo queue behind it (`export_slot`).
    ///
    /// The pooled store refuses writes, so the export's receipts (#56) are drained from the
    /// reader and recorded on the writer afterwards (one short insert batch under the store
    /// mutex): a later `sync_from_git` of the merged PR then keeps their export provenance.
    fn mcp_export_git(&self, session_key: &str, msg: &Value, call: &ToolCall<'_>) -> Value {
        let _slot = self.mcp().export_slot();
        self.mcp_pooled_read_then(session_key, msg, call, |reader, response| {
            let pending = reader.take_pending_export_receipts();
            if pending.is_empty() {
                return;
            }
            let n = pending.len();
            let recorded = sace_engine::ObjectStore::record_export_provenance(
                &mut *self.mcp().store_lock(),
                &pending,
            );
            let summary = match recorded {
                Ok(()) => json!({ "recorded": n }),
                Err(e) => json!({ "recorded": 0, "error": e.to_string() }),
            };
            if let Some(o) = response.result.as_object_mut() {
                o.insert("export_receipts".into(), summary);
            }
        })
    }
}

impl McpBackend for RepoHandle {
    fn handle_jsonrpc(&self, session_key: &str, msg: &Value) -> Option<Value> {
        self.dispatch_jsonrpc(session_key, msg, None, None)
    }

    fn handle_authenticated_jsonrpc(
        &self,
        session_key: &str,
        msg: &Value,
        claims: &AgentClaims,
    ) -> Option<Value> {
        self.dispatch_jsonrpc(session_key, msg, Some(claims), None)
            .map(authenticated_tool_reply)
    }

    fn tx_binding(&self, tx_id: u64) -> Option<TxBinding> {
        let row = self.mcp_tx_binding(tx_id)?;
        let state = match row.state {
            McpTxState::Open | McpTxState::Committing => TxBindingState::Open,
            McpTxState::Committed | McpTxState::Aborted => TxBindingState::Closed,
            McpTxState::Expired => TxBindingState::Expired,
        };
        Some(TxBinding {
            agent_id: row.agent_id,
            session_id: row.session_id,
            ref_name: row.ref_name,
            state,
        })
    }

    fn session_txs(&self, session_id: &str) -> Vec<u64> {
        self.mcp_session_txs(session_id)
    }

    fn idempotency_log(&self) -> Option<&dyn IdempotencyLog> {
        Some(self)
    }

    fn handle_hosted_jsonrpc(
        self: Arc<Self>,
        session_key: &str,
        msg: &Value,
        claims: &AgentClaims,
    ) -> Option<Value> {
        self.dispatch_jsonrpc(session_key, msg, Some(claims), Some(&self))
            .map(authenticated_tool_reply)
    }
}

/// MCP `Idempotency-Key`s in the repo DB's `idempotency_keys` (Model 20 `idemLog`): a reply
/// recorded before a crash replays after it, and a reservation left pending by a crash keeps
/// answering "in flight" (never re-executed) until the retention prune.
impl IdempotencyLog for RepoHandle {
    fn claim(&self, agent_id: &str, key: &str, fingerprint: &str) -> IdempotencyClaim {
        let now = self.tx_store().now_ms();
        match self
            .tx_store()
            .store()
            .reserve_idempotency(agent_id, key, fingerprint, now)
        {
            Ok(None) => IdempotencyClaim::Fresh,
            Ok(Some(record)) if record.request_hash != fingerprint => IdempotencyClaim::Mismatch,
            Ok(Some(record)) if record.is_pending() => IdempotencyClaim::InFlight,
            Ok(Some(record)) => match serde_json::from_str(&record.response_json) {
                Ok(reply) => IdempotencyClaim::Replay(reply),
                Err(e) => IdempotencyClaim::Unavailable(format!("stored reply unreadable: {e}")),
            },
            Err(e) => IdempotencyClaim::Unavailable(e.to_string()),
        }
    }

    fn finish(&self, agent_id: &str, key: &str, fingerprint: &str, reply: &Value) {
        let reply = reply.to_string();
        if let Err(e) = retry_busy(|| {
            self.tx_store()
                .store_idempotency(agent_id, key, fingerprint, 200, &reply)
        }) {
            // The reservation stays pending: retries answer "in flight", never re-execute.
            eprintln!(
                "sace-server: repo `{}`: recording an idempotent reply failed: {e}",
                self.repo_id()
            );
        }
    }

    fn abandon(&self, agent_id: &str, key: &str, fingerprint: &str) {
        if let Err(e) = retry_busy(|| {
            self.tx_store()
                .store()
                .release_idempotency(agent_id, key, fingerprint)
        }) {
            // A leaked reservation answers "in flight" until the prune.
            eprintln!(
                "sace-server: repo `{}`: releasing an idempotency reservation failed: {e}",
                self.repo_id()
            );
        }
    }
}

/// Attempts of an idempotency-log settlement that keeps hitting `SQLITE_BUSY` (#284).
const IDEMPOTENCY_SETTLE_ATTEMPTS: u32 = 6;

/// Run `op`, retrying a transient `SQLITE_BUSY` with a short bounded backoff (10..160 ms, about
/// 0.3 s in all; #284): a briefly busy WAL must not leave a key `InFlight` (a 409 for every
/// retry) until the retention prune. Any other error, or the last attempt's, is returned.
fn retry_busy<T, E: std::fmt::Display>(mut op: impl FnMut() -> Result<T, E>) -> Result<T, E> {
    let mut attempt = 1;
    loop {
        match op() {
            Err(e)
                if attempt < IDEMPOTENCY_SETTLE_ATTEMPTS
                    && crate::compiler_pool::is_sqlite_busy(&e) =>
            {
                std::thread::sleep(std::time::Duration::from_millis(5 << attempt));
                attempt += 1;
            }
            outcome => return outcome,
        }
    }
}

#[cfg(test)]
mod settle_retry_tests {
    use super::{IDEMPOTENCY_SETTLE_ATTEMPTS, retry_busy};
    use std::cell::Cell;

    /// #284: a settlement that hits `SQLITE_BUSY` is retried until it lands (bounded); any
    /// other error is returned at once.
    #[test]
    fn settlement_retries_sqlite_busy_then_lands_and_stays_bounded() {
        let calls = Cell::new(0);
        let landed = retry_busy(|| {
            calls.set(calls.get() + 1);
            if calls.get() < 3 {
                Err("backend: database is locked")
            } else {
                Ok("recorded")
            }
        });
        assert_eq!(landed, Ok("recorded"));
        assert_eq!(calls.get(), 3, "two busy attempts, then it lands");

        calls.set(0);
        let busy: Result<(), _> = retry_busy(|| {
            calls.set(calls.get() + 1);
            Err("database is busy")
        });
        assert!(busy.is_err());
        assert_eq!(calls.get(), IDEMPOTENCY_SETTLE_ATTEMPTS, "bounded");

        calls.set(0);
        let fatal: Result<(), _> = retry_busy(|| {
            calls.set(calls.get() + 1);
            Err("no such table: idempotency_keys")
        });
        assert!(fatal.is_err());
        assert_eq!(calls.get(), 1, "a non-transient error is never retried");
    }
}

/// Tracked initial imports kept for `GET /v1/repos/{repo}/import-status`; beyond this the
/// oldest FINISHED entry is evicted (running imports are never evicted).
pub const MAX_TRACKED_IMPORTS: usize = 1024;

/// Lifecycle of one `POST /v1/repos` initial import (`import: true`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ImportState {
    /// The adapter import runs on the blocking pool; the repo is NOT registered yet.
    Running,
    /// The root `main` commit is written and the repo is registered.
    Succeeded,
    /// The import failed and was rolled back: the repo is not registered and a DB file the
    /// import created was removed.
    Failed,
}

/// What a running import is doing right now (`git_url` imports clone first).
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ImportPhase {
    /// `git clone` of the request's `git_url` into the server-managed checkout.
    Cloning,
    /// The language adapters parse the checkout into the symbol graph.
    Importing,
}

/// Counts and root commit of a successful initial import.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize)]
pub struct ImportSummary {
    pub symbols: usize,
    pub containers: usize,
    /// Root commit now at the repo's `main` ref.
    pub commit_id: String,
}

/// One tracked import as reported by `GET /v1/repos/{repo}/import-status`.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize)]
pub struct ImportStatus {
    pub repo_id: String,
    pub state: ImportState,
    /// Progress of a running `git_url` import ([`ImportPhase`]); absent otherwise.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub phase: Option<ImportPhase>,
    pub started_at_ms: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub finished_at_ms: Option<u64>,
    /// `symbols`, `containers` and `commit_id` once [`ImportState::Succeeded`].
    #[serde(flatten)]
    pub summary: Option<ImportSummary>,
    /// Why the import failed ([`ImportState::Failed`] only).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub error: Option<String>,
}

/// Refusal of [`ImportTracker::begin`]: an import of that repo is already running.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ImportRunning;

/// Per-server status table of initial imports (`running` -> `succeeded` / `failed`), keyed by
/// `repo_id`. At most one import per repo runs at a time ([`Self::begin`] hands out an exclusive
/// [`ImportTicket`]); finished entries stay queryable until evicted ([`MAX_TRACKED_IMPORTS`]).
pub struct ImportTracker {
    clock: Arc<dyn Clock>,
    statuses: Mutex<BTreeMap<String, ImportStatus>>,
}

impl std::fmt::Debug for ImportTracker {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("ImportTracker")
            .field("tracked", &self.statuses().len())
            .finish_non_exhaustive()
    }
}

impl ImportTracker {
    pub fn new(clock: Arc<dyn Clock>) -> Self {
        Self {
            clock,
            statuses: Mutex::new(BTreeMap::new()),
        }
    }

    fn statuses(&self) -> MutexGuard<'_, BTreeMap<String, ImportStatus>> {
        self.statuses.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Mark `repo_id`'s import `running` and return its exclusive ticket; refused while another
    /// import of `repo_id` is running. A previous finished status of `repo_id` is replaced.
    pub fn begin(self: &Arc<Self>, repo_id: &str) -> Result<ImportTicket, ImportRunning> {
        let mut statuses = self.statuses();
        if statuses
            .get(repo_id)
            .is_some_and(|s| s.state == ImportState::Running)
        {
            return Err(ImportRunning);
        }
        if !statuses.contains_key(repo_id) && statuses.len() >= MAX_TRACKED_IMPORTS {
            let oldest = statuses
                .values()
                .filter(|s| s.state != ImportState::Running)
                .min_by_key(|s| (s.finished_at_ms, s.repo_id.clone()))
                .map(|s| s.repo_id.clone());
            if let Some(oldest) = oldest {
                statuses.remove(&oldest);
            }
        }
        statuses.insert(
            repo_id.to_string(),
            ImportStatus {
                repo_id: repo_id.to_string(),
                state: ImportState::Running,
                phase: None,
                started_at_ms: self.clock.now_ms(),
                finished_at_ms: None,
                summary: None,
                error: None,
            },
        );
        Ok(ImportTicket {
            tracker: Arc::clone(self),
            repo_id: repo_id.to_string(),
            finished: false,
        })
    }

    /// The tracked status of `repo_id`'s latest import, if any.
    pub fn status(&self, repo_id: &str) -> Option<ImportStatus> {
        self.statuses().get(repo_id).cloned()
    }

    /// `true` while an import of `repo_id` is running.
    pub fn is_running(&self, repo_id: &str) -> bool {
        self.statuses()
            .get(repo_id)
            .is_some_and(|s| s.state == ImportState::Running)
    }

    fn set_phase(&self, repo_id: &str, phase: ImportPhase) {
        if let Some(status) = self.statuses().get_mut(repo_id)
            && status.state == ImportState::Running
        {
            status.phase = Some(phase);
        }
    }

    fn finish(&self, repo_id: &str, outcome: Result<ImportSummary, String>) {
        let now = self.clock.now_ms();
        if let Some(status) = self.statuses().get_mut(repo_id) {
            status.finished_at_ms = Some(now);
            status.phase = None;
            match outcome {
                Ok(summary) => {
                    status.state = ImportState::Succeeded;
                    status.summary = Some(summary);
                    status.error = None;
                }
                Err(error) => {
                    status.state = ImportState::Failed;
                    status.summary = None;
                    status.error = Some(error);
                }
            }
        }
    }
}

/// Exclusive claim on one repo's running import. [`Self::finish`] records the outcome; a ticket
/// dropped unfinished (panicking or cancelled import task) records `failed`, so a status can
/// never stick at `running`.
#[derive(Debug)]
pub struct ImportTicket {
    tracker: Arc<ImportTracker>,
    repo_id: String,
    finished: bool,
}

impl ImportTicket {
    pub fn repo_id(&self) -> &str {
        &self.repo_id
    }

    /// Report the running import's current [`ImportPhase`].
    pub fn set_phase(&self, phase: ImportPhase) {
        self.tracker.set_phase(&self.repo_id, phase);
    }

    /// Record the import outcome (`Err` carries the client-facing failure message).
    pub fn finish(mut self, outcome: Result<ImportSummary, String>) {
        self.finished = true;
        self.tracker.finish(&self.repo_id, outcome);
    }
}

impl Drop for ImportTicket {
    fn drop(&mut self) {
        if !self.finished {
            self.tracker.finish(
                &self.repo_id,
                Err("import task ended without reporting an outcome".to_string()),
            );
        }
    }
}

/// Import `repo_root` as `repo_id`'s root `main` commit with the registry's default adapters and
/// register the repo ONLY on success, failing closed (see [`import_fail_closed_with`]).
/// Synchronous (runs the language adapters): call it from the blocking pool.
pub fn import_repo_fail_closed(
    registry: &crate::registry::RepoRegistry,
    repo_id: &str,
    repo_root: &std::path::Path,
    agent_id: &str,
) -> Result<ImportSummary, RegistryError> {
    import_fail_closed_with(registry, repo_id, || {
        registry.import_repo(repo_id, repo_root, agent_id)
    })
}

/// Run `import` (which must register `repo_id` only after writing its root commit) and count the
/// imported graph. On ANY failure the import is rolled back: an entry registered by this import
/// is unregistered and a DB file that did not exist before is removed (with its `-wal` / `-shm`
/// / `-journal` siblings), so a half-written DB is never registered as healthy nor blocks a
/// retry. A repo that was already registered or whose DB pre-existed is never touched.
pub fn import_fail_closed_with(
    registry: &crate::registry::RepoRegistry,
    repo_id: &str,
    import: impl FnOnce() -> Result<crate::registry::ImportOutcome, RegistryError>,
) -> Result<ImportSummary, RegistryError> {
    if registry.get_entry(repo_id).is_some() {
        return Err(RegistryError::AlreadyRegistered(repo_id.to_string()));
    }
    let db_path = registry.db_path_for(repo_id)?;
    let fresh_db = !sqlite_files(&db_path).iter().any(|p| p.exists());
    let result = import().and_then(|outcome| {
        import_summary(&outcome, registry.config().store_cache_cap).map_err(|e| {
            RegistryError::Store {
                repo_id: repo_id.to_string(),
                message: format!("imported graph is unreadable: {e}"),
            }
        })
    });
    if let Err(e) = &result
        && !matches!(e, RegistryError::AlreadyRegistered(_))
    {
        rollback_import(registry, repo_id, &db_path, fresh_db);
    }
    result
}

/// `db_path` and the `SQLite` side files it may own.
fn sqlite_files(db_path: &std::path::Path) -> [std::path::PathBuf; 4] {
    let with_suffix = |suffix: &str| {
        let mut name = db_path.as_os_str().to_os_string();
        name.push(suffix);
        std::path::PathBuf::from(name)
    };
    [
        db_path.to_path_buf(),
        with_suffix("-wal"),
        with_suffix("-shm"),
        with_suffix("-journal"),
    ]
}

fn rollback_import(
    registry: &crate::registry::RepoRegistry,
    repo_id: &str,
    db_path: &std::path::Path,
    fresh_db: bool,
) {
    if registry.get_entry(repo_id).is_some()
        && let Err(e) = registry.unregister_repo(repo_id)
    {
        eprintln!("sace-server: rollback of failed import `{repo_id}` could not unregister: {e}");
    }
    if !fresh_db || registry.get_entry(repo_id).is_some() {
        return;
    }
    for path in sqlite_files(db_path) {
        if let Err(e) = std::fs::remove_file(&path)
            && e.kind() != std::io::ErrorKind::NotFound
        {
            eprintln!(
                "sace-server: rollback of failed import `{repo_id}` could not remove `{}`: {e}",
                path.display()
            );
        }
    }
}

/// Symbol / container counts of `outcome`'s root commit, read on a dedicated connection that is
/// closed before returning (so a rollback can remove the DB file).
fn import_summary(
    outcome: &crate::registry::ImportOutcome,
    cache_cap: usize,
) -> Result<ImportSummary, sace_engine::StoreError> {
    let store = SqliteStore::open(&outcome.entry.db_path, cache_cap.max(1))?;
    let commit = sace_engine::ObjectStore::get_commit(&store, &outcome.commit_id)?;
    let snapshot = sace_engine::ObjectStore::get_snapshot(&store, &commit.snapshot_id)?;
    Ok(ImportSummary {
        symbols: snapshot.symbols.len(),
        containers: snapshot.containers.len(),
        commit_id: outcome.commit_id.clone(),
    })
}

/// Open `repo_id`'s handle, mapping registry failures onto delta HTTP errors.
fn open_handle(state: &AppState, repo_id: &str) -> Result<Arc<RepoHandle>, DeltaError> {
    state.registry.open_or_get(repo_id).map_err(|e| match e {
        RegistryError::NotFound(_) | RegistryError::InvalidRepoId(_) => {
            DeltaError::RepoNotFound(repo_id.to_string())
        }
        other => DeltaError::Internal(other.to_string()),
    })
}

impl DeltaBackend for AppState {
    fn snapshot_delta(
        &self,
        _claims: &AgentClaims,
        repo_id: &str,
        base_snapshot_id: &str,
        target_snapshot_id: &str,
    ) -> Result<DeltaBundle, DeltaError> {
        let handle = open_handle(self, repo_id)?;
        delta::compute_snapshot_delta(
            handle.store().as_ref(),
            handle.adapter().as_ref(),
            base_snapshot_id,
            target_snapshot_id,
        )
    }

    fn tx_delta(
        &self,
        claims: &AgentClaims,
        repo_id: &str,
        tx_id: &str,
    ) -> Result<DeltaBundle, DeltaError> {
        let id: u64 = tx_id
            .parse()
            .map_err(|_| DeltaError::TxNotFound(tx_id.to_string()))?;
        let handle = open_handle(self, repo_id)?;
        handle
            .mcp()
            .tx_delta(handle.adapter().as_ref(), &claims.agent_id, id)
    }
}

/// [`ObjectStore`] view of the repo's shared pooled-reader store for the pooled read path
/// ([`McpServer`] tools take `&mut dyn ObjectStore`). Every read forwards to the inner store (on
/// `SqliteStore`: a pooled read-only WAL connection in its own read transaction, never the
/// runtime's writer) and every write is REFUSED, so the read path can never open a second
/// writer. EVERY trait method is forwarded, defaulted ones included: a default here would
/// silently replace the store's indexed answer (`runtime_edges_to` defaults to empty,
/// `resolve_git_sha` to `None`); `read_pool_tests` trips when the trait grows.
mod pooled_reads {
    use sace_engine::{
        ContainerTally, DeltaCommit, ExportProvenance, ObjectStore, ScoredSymbol, SearchFilter,
        StoreError, UnresolvedEdge,
    };
    use sace_model::{
        Commit, CommitId, Container, ContainerId, RefName, RuntimeEdge, ScopeKey, Snapshot,
        SnapshotId, SymbolId, SymbolVersion, VersionHash,
    };
    use std::collections::{BTreeMap, BTreeSet};

    /// Read-only view of a shared store.
    pub(super) struct PooledReads<'a>(pub(super) &'a dyn ObjectStore);

    fn refused(op: &str) -> StoreError {
        StoreError::Backend(format!("`{op}` refused: the pooled read path is read-only"))
    }

    impl ObjectStore for PooledReads<'_> {
        fn put_snapshot(&mut self, _snapshot: Snapshot) -> Result<SnapshotId, StoreError> {
            Err(refused("put_snapshot"))
        }

        fn get_snapshot(&self, id: &str) -> Result<Snapshot, StoreError> {
            self.0.get_snapshot(id)
        }

        fn has_snapshot(&self, id: &str) -> bool {
            self.0.has_snapshot(id)
        }

        fn put_commit(&mut self, _commit: Commit) -> Result<CommitId, StoreError> {
            Err(refused("put_commit"))
        }

        fn get_commit(&self, id: &str) -> Result<Commit, StoreError> {
            self.0.get_commit(id)
        }

        fn get_ref(&self, name: &str) -> Result<CommitId, StoreError> {
            self.0.get_ref(name)
        }

        fn list_refs(&self) -> BTreeMap<RefName, CommitId> {
            self.0.list_refs()
        }

        fn delete_ref(&mut self, _name: &str) -> Result<CommitId, StoreError> {
            Err(refused("delete_ref"))
        }

        fn cas_ref(
            &mut self,
            _name: &str,
            _expected: Option<&str>,
            _new_commit: CommitId,
        ) -> Result<(), StoreError> {
            Err(refused("cas_ref"))
        }

        fn ancestors(&self, commit_id: &str) -> Result<BTreeSet<CommitId>, StoreError> {
            self.0.ancestors(commit_id)
        }

        fn pin_snapshot(
            &mut self,
            _pin_id: &str,
            _snapshot_id: SnapshotId,
        ) -> Result<(), StoreError> {
            Err(refused("pin_snapshot"))
        }

        fn narrow_pin(
            &mut self,
            _pin_id: &str,
            _keep_snapshot: SnapshotId,
        ) -> Result<(), StoreError> {
            Err(refused("narrow_pin"))
        }

        fn unpin(&mut self, _pin_id: &str) {
            // Read-only view: it never pins, so there is nothing to release.
        }

        fn gc_sweep(&mut self) -> usize {
            0
        }

        fn get_symbol_in_snapshot(
            &self,
            snapshot_id: &str,
            symbol_id: &str,
        ) -> Result<Option<SymbolVersion>, StoreError> {
            self.0.get_symbol_in_snapshot(snapshot_id, symbol_id)
        }

        fn get_symbols_in_snapshot(
            &self,
            snapshot_id: &str,
            symbol_ids: &BTreeSet<SymbolId>,
        ) -> Result<BTreeMap<SymbolId, SymbolVersion>, StoreError> {
            self.0.get_symbols_in_snapshot(snapshot_id, symbol_ids)
        }

        fn symbol_versions_in_snapshot(
            &self,
            snapshot_id: &str,
            symbol_ids: &BTreeSet<SymbolId>,
        ) -> Result<BTreeMap<SymbolId, VersionHash>, StoreError> {
            self.0.symbol_versions_in_snapshot(snapshot_id, symbol_ids)
        }

        fn search_symbols_in_snapshot(
            &self,
            snapshot_id: &str,
            query: &str,
            limit: usize,
        ) -> Result<Vec<SymbolVersion>, StoreError> {
            self.0.search_symbols_in_snapshot(snapshot_id, query, limit)
        }

        fn list_containers_in_snapshot(
            &self,
            snapshot_id: &str,
            prefix: &str,
        ) -> Result<Vec<Container>, StoreError> {
            self.0.list_containers_in_snapshot(snapshot_id, prefix)
        }

        fn container_members_in_snapshot(
            &self,
            snapshot_id: &str,
            container_id: &str,
        ) -> Result<Vec<SymbolVersion>, StoreError> {
            self.0
                .container_members_in_snapshot(snapshot_id, container_id)
        }

        fn container_paths_in_snapshot(
            &self,
            snapshot_id: &str,
        ) -> Result<BTreeSet<String>, StoreError> {
            self.0.container_paths_in_snapshot(snapshot_id)
        }

        fn container_count_in_snapshot(&self, snapshot_id: &str) -> Result<usize, StoreError> {
            self.0.container_count_in_snapshot(snapshot_id)
        }

        fn get_closure_snapshot(
            &self,
            snapshot_id: &str,
            seed_containers: &BTreeSet<ContainerId>,
        ) -> Result<Snapshot, StoreError> {
            self.0.get_closure_snapshot(snapshot_id, seed_containers)
        }

        fn get_containers_in_snapshot(
            &self,
            snapshot_id: &str,
            container_ids: &BTreeSet<ContainerId>,
        ) -> Result<BTreeMap<ContainerId, Container>, StoreError> {
            self.0
                .get_containers_in_snapshot(snapshot_id, container_ids)
        }

        fn get_container_slice(
            &self,
            snapshot_id: &str,
            container_ids: &BTreeSet<ContainerId>,
        ) -> Result<Snapshot, StoreError> {
            self.0.get_container_slice(snapshot_id, container_ids)
        }

        fn reverse_callers_in_snapshot(
            &self,
            snapshot_id: &str,
            target_id: &str,
        ) -> Result<BTreeSet<SymbolId>, StoreError> {
            self.0.reverse_callers_in_snapshot(snapshot_id, target_id)
        }

        fn find_scope_collision_in_snapshot(
            &self,
            snapshot_id: &str,
            key: &ScopeKey,
            exclude: &BTreeSet<SymbolId>,
        ) -> Result<Option<SymbolId>, StoreError> {
            self.0
                .find_scope_collision_in_snapshot(snapshot_id, key, exclude)
        }

        fn find_container_by_path_in_snapshot(
            &self,
            snapshot_id: &str,
            path: &str,
        ) -> Result<Option<ContainerId>, StoreError> {
            self.0.find_container_by_path_in_snapshot(snapshot_id, path)
        }

        fn find_container_by_path_prefix(
            &self,
            snapshot_id: &str,
            prefix: &str,
        ) -> Result<Option<ContainerId>, StoreError> {
            self.0.find_container_by_path_prefix(snapshot_id, prefix)
        }

        fn symbols_named_in_snapshot(
            &self,
            snapshot_id: &str,
            names: &BTreeSet<String>,
        ) -> Result<BTreeMap<SymbolId, SymbolVersion>, StoreError> {
            self.0.symbols_named_in_snapshot(snapshot_id, names)
        }

        fn grep_in_snapshot(
            &self,
            snapshot_id: &str,
            pattern: &str,
            limit: usize,
        ) -> Result<Vec<SymbolVersion>, StoreError> {
            self.0.grep_in_snapshot(snapshot_id, pattern, limit)
        }

        fn grep_filtered_in_snapshot(
            &self,
            snapshot_id: &str,
            pattern: &str,
            path_prefix: &str,
            limit: usize,
        ) -> Result<Vec<SymbolVersion>, StoreError> {
            self.0
                .grep_filtered_in_snapshot(snapshot_id, pattern, path_prefix, limit)
        }

        fn changed_containers_between(
            &self,
            base_snapshot_id: &str,
            target_snapshot_id: &str,
        ) -> Result<Option<BTreeSet<ContainerId>>, StoreError> {
            self.0
                .changed_containers_between(base_snapshot_id, target_snapshot_id)
        }

        fn search_symbols_bm25_in_snapshot(
            &self,
            snapshot_id: &str,
            query: &str,
            filter: &SearchFilter,
        ) -> Result<Vec<ScoredSymbol>, StoreError> {
            self.0
                .search_symbols_bm25_in_snapshot(snapshot_id, query, filter)
        }

        fn search_symbols_filtered_in_snapshot(
            &self,
            snapshot_id: &str,
            query: &str,
            filter: &SearchFilter,
        ) -> Result<Vec<SymbolVersion>, StoreError> {
            self.0
                .search_symbols_filtered_in_snapshot(snapshot_id, query, filter)
        }

        fn unresolved_edge_stats_in_snapshot(
            &self,
            snapshot_id: &str,
            target_name: &str,
        ) -> Result<(usize, usize), StoreError> {
            self.0
                .unresolved_edge_stats_in_snapshot(snapshot_id, target_name)
        }

        fn record_runtime_edges(&mut self, _edges: &[RuntimeEdge]) -> Result<usize, StoreError> {
            Err(refused("record_runtime_edges"))
        }

        fn runtime_edges_to(&self, target_id: &str) -> Result<Vec<RuntimeEdge>, StoreError> {
            self.0.runtime_edges_to(target_id)
        }

        fn runtime_edge_count(&self) -> Result<usize, StoreError> {
            self.0.runtime_edge_count()
        }

        fn edge_tallies_in_snapshot(
            &self,
            snapshot_id: &str,
        ) -> Result<Vec<ContainerTally>, StoreError> {
            self.0.edge_tallies_in_snapshot(snapshot_id)
        }

        fn unresolved_edges_in_snapshot(
            &self,
            snapshot_id: &str,
            path_prefix: &str,
        ) -> Result<Vec<UnresolvedEdge>, StoreError> {
            self.0
                .unresolved_edges_in_snapshot(snapshot_id, path_prefix)
        }

        fn record_git_sha(&mut self, _git_sha: &str, _commit_id: &str) -> Result<(), StoreError> {
            Err(refused("record_git_sha"))
        }

        fn record_export_provenance(
            &mut self,
            _receipts: &[(SymbolId, VersionHash, ExportProvenance)],
        ) -> Result<(), StoreError> {
            Err(refused("record_export_provenance"))
        }

        fn lookup_export_provenance(
            &self,
            symbol_id: &str,
            version_hash: &str,
        ) -> Result<Option<ExportProvenance>, StoreError> {
            self.0.lookup_export_provenance(symbol_id, version_hash)
        }

        fn resolve_git_sha(&self, sha_or_prefix: &str) -> Result<Option<CommitId>, StoreError> {
            self.0.resolve_git_sha(sha_or_prefix)
        }

        fn record_git_ref_cursor(
            &mut self,
            _ref_name: &str,
            _git_sha: &str,
            _commit_id: &str,
        ) -> Result<(), StoreError> {
            Err(refused("record_git_ref_cursor"))
        }

        fn get_git_ref_cursor(
            &self,
            ref_name: &str,
        ) -> Result<Option<(String, CommitId)>, StoreError> {
            self.0.get_git_ref_cursor(ref_name)
        }

        fn supports_delta_commit(&self) -> bool {
            self.0.supports_delta_commit()
        }

        fn commit_delta(
            &mut self,
            _ref_name: &str,
            _expected_parent_commit: &str,
            _parent_snapshot_id: &str,
            _new_snapshot_id: SnapshotId,
            _commit: Commit,
            _delta_symbols: &BTreeMap<SymbolId, SymbolVersion>,
            _delta_containers: &BTreeMap<ContainerId, Container>,
        ) -> Result<CommitId, StoreError> {
            Err(refused("commit_delta"))
        }

        fn commit_delta_full(&mut self, _delta: DeltaCommit<'_>) -> Result<CommitId, StoreError> {
            Err(refused("commit_delta_full"))
        }

        fn commit_git_sync(
            &mut self,
            _landing: sace_engine::GitSyncLanding<'_>,
            _git_sha: &str,
        ) -> Result<CommitId, StoreError> {
            Err(refused("commit_git_sync"))
        }
    }
}

impl McpRuntime {
    /// Phase 1 of `run_tests(record_runtime_edges: true)` under the server lock and the store
    /// mutex; returns with both released (see [`sace_mcp::runtime_trace`]).
    fn prepare_traced_run(
        &self,
        args: &Value,
    ) -> Result<sace_mcp::runtime_trace::TracedRun, String> {
        let inner = self.lock();
        let mut store = self.store_lock();
        inner.server.prepare_traced_run(&mut *store, args)
    }

    /// Phase 3: map and record the observed edges under the store mutex.
    fn record_traced_run(
        &self,
        outcome: sace_mcp::runtime_trace::TracedOutcome,
        adapter: &dyn LanguageAdapter,
    ) -> Result<Value, String> {
        let _inner = self.lock();
        let mut store = self.store_lock();
        outcome.record(&mut *store, adapter)
    }

    /// Run `call` on this repo's ONE writer connection, under the same `inner` -> `store` lock
    /// order as MCP tool calls, so a server-side writer (REST `git/pull`) never races the
    /// committer with a second writer connection.
    pub fn with_writer_store<R>(&self, call: impl FnOnce(&mut SqliteStore) -> R) -> R {
        let _inner = self.lock();
        let mut store = self.store_lock();
        call(&mut store)
    }
}

impl RepoHandle {
    /// `run_tests(record_runtime_edges: true)`: like [`Self::mcp_run_tests`] (same test slots and
    /// per-slot Cargo target dirs), the command runs holding NO server or store lock; only
    /// planning and the final edge recording take them.
    fn mcp_run_tests_traced(&self, call: &ToolCall<'_>) -> Value {
        let Some(_target_reservation) = self.mcp().reserve_test_target() else {
            return tool_reply(
                call.id.clone(),
                false,
                no_warnings(),
                json!({ "error": "server is shutting down" }),
            );
        };
        let is_cargo = is_cargo_run(call.args);
        let slot = self.mcp().test_slot(self.repo_id(), is_cargo);
        let adapter = self.adapter();
        let result = self
            .mcp()
            .prepare_traced_run(call.args)
            .map(|run| run.with_warm_workspace_slot(&slot.workspace, &slot.state))
            .map(|run| match &slot.cargo_target {
                Some(dir) => run.with_cargo_target_dir(dir),
                None => run,
            })
            .and_then(|run| run.execute(adapter.as_ref()))
            .and_then(|outcome| self.mcp().record_traced_run(outcome, adapter.as_ref()));
        match result {
            Ok(value) => tool_reply(call.id.clone(), true, no_warnings(), value),
            Err(msg) => tool_reply(
                call.id.clone(),
                false,
                no_warnings(),
                json!({ "error": msg }),
            ),
        }
    }
}

/// Durable `(agent, session)` bindings, persist-before-ack staging and crash hydration of MCP
/// txs (Model 20, `models/durable_tx_restart.qnt`; `proofs/SACE/DurableTxRestart.lean`). Every
/// issued `tx_id` has one `mcp_txs` row: its owner `(agent_id, session_id)`, its leased
/// `active_txs` row and the serialized staged tx, written BEFORE the corresponding call is
/// acknowledged and tombstoned (never deleted while live) on commit / abort / expiry.
impl RepoHandle {
    fn durable_now_ms(&self) -> u64 {
        self.mcp().clock.now_ms()
    }

    /// Persist `tx` (serialized staged state and base) into its OPEN `mcp_txs` row. A tx with no
    /// open row (unbound, or closed meanwhile: its lease check refuses it) has nothing to persist.
    fn persist_staged(&self, tx: &TxHandle) -> Result<(), String> {
        let bytes = serde_json::to_vec(tx).map_err(|e| e.to_string())?;
        self.tx_store()
            .store()
            .save_mcp_tx_staged(
                tx.tx_id,
                &tx.base_snapshot_id,
                &bytes,
                self.durable_now_ms(),
            )
            .map(|_| ())
            .map_err(|e| e.to_string())
    }

    /// Bind freshly opened `tx` to `(agent, session_key)` with its (empty) staged state.
    fn bind_mcp_tx(
        &self,
        tx: &TxHandle,
        session_key: &str,
        durable_tx_id: &str,
        lease_ms: u64,
    ) -> Result<(), String> {
        let now = self.durable_now_ms();
        let row = McpTxRow {
            engine_tx_id: tx.tx_id,
            agent_id: tx.agent_id.clone(),
            session_id: session_key.to_string(),
            ref_name: tx.target_ref.clone(),
            base_snapshot_id: tx.base_snapshot_id.clone(),
            durable_tx_id: durable_tx_id.to_string(),
            lease_ms,
            state: McpTxState::Open,
            staged_tx: serde_json::to_vec(tx).map_err(|e| e.to_string())?,
            staged_version: 0,
            created_at_ms: now,
            updated_at_ms: now,
        };
        match self.tx_store().store().insert_mcp_tx(&row) {
            Ok(true) => Ok(()),
            Ok(false) => Err(format!("tx id {} is already bound", tx.tx_id)),
            Err(e) => Err(e.to_string()),
        }
    }

    /// Tombstone `tx_id`'s binding (best effort: logged on failure).
    fn close_binding(&self, tx_id: u64, state: McpTxState) {
        self.mcp().lock().presence.remove(&tx_id);
        if let Err(e) = self
            .tx_store()
            .store()
            .close_mcp_tx(tx_id, state, self.durable_now_ms())
        {
            eprintln!(
                "sace-server: repo `{}`: closing the durable binding of tx {tx_id} failed: {e}",
                self.repo_id()
            );
        } else {
            self.test_queue().close(tx_id);
        }
    }

    /// The durable binding of MCP tx `tx_id` (any state).
    pub fn mcp_tx_binding(&self, tx_id: u64) -> Option<McpTxRow> {
        self.tx_store().store().get_mcp_tx(tx_id).ok().flatten()
    }

    /// Open MCP txs durably bound to `session_id`.
    pub fn mcp_session_txs(&self, session_id: &str) -> Vec<u64> {
        self.tx_store()
            .store()
            .list_mcp_txs(Some(McpTxState::Open))
            .unwrap_or_default()
            .into_iter()
            .filter(|row| row.session_id == session_id)
            .map(|row| row.engine_tx_id)
            .collect()
    }

    /// Crash recovery (a server restart, or an LRU reopen of this handle): re-open every OPEN
    /// durable MCP tx in the fresh runtime under its own id, with exactly its last acknowledged
    /// staged state, its lease link and its base pinned. A tx whose lease is dead (or whose row is
    /// unreadable) is tombstoned `Expired` (every later call answers `410`); a tx that crashed
    /// mid-commit is too, since its commit may have landed (at most one commit per tx). Returns
    /// how many txs were re-opened.
    pub(crate) fn hydrate_mcp_txs(&self) -> Result<usize, TxStoreError> {
        let store = self.tx_store().store();
        let now = self.durable_now_ms();
        // Gates of txs that can never commit again (no live binding row) are dead weight; a
        // live tx's gate survives so its recovered commit fails closed until re-tested.
        store.prune_orphan_tx_test_gates()?;
        for row in store.list_mcp_txs(Some(McpTxState::Committing))? {
            store.close_mcp_tx(row.engine_tx_id, McpTxState::Expired, now)?;
            self.mcp().release_tx_pin(row.engine_tx_id);
            let _ = store.delete_active_tx(&row.durable_tx_id, None);
            eprintln!(
                "sace-server: repo `{}`: tx {} crashed mid-commit; its outcome is unknown, so it \
                 is expired instead of re-opened",
                self.repo_id(),
                row.engine_tx_id
            );
        }
        let mut hydrated = 0;
        for row in store.list_mcp_txs(Some(McpTxState::Open))? {
            let tx_id = row.engine_tx_id;
            if self.mcp().tx_snapshot(tx_id).is_some() {
                continue;
            }
            let lease = store
                .get_active_tx(&row.durable_tx_id)?
                .filter(|lease| lease.lease_expires_at_ms > now);
            let Some(lease) = lease else {
                store.close_mcp_tx(tx_id, McpTxState::Expired, now)?;
                self.mcp().release_tx_pin(tx_id);
                let _ = store.delete_active_tx(&row.durable_tx_id, None);
                continue;
            };
            let reopened = serde_json::from_slice::<TxHandle>(&row.staged_tx)
                .map_err(|e| e.to_string())
                .and_then(|tx| {
                    if tx.tx_id == tx_id && tx.agent_id == row.agent_id {
                        self.mcp().hydrate_tx(tx, &row.session_id)
                    } else {
                        Err("stored tx does not match its binding".to_string())
                    }
                });
            if let Err(e) = reopened {
                eprintln!(
                    "sace-server: repo `{}`: could not re-open tx {tx_id} ({e}); expiring it",
                    self.repo_id()
                );
                store.close_mcp_tx(tx_id, McpTxState::Expired, now)?;
                self.mcp().release_tx_pin(tx_id);
                let _ = store.delete_active_tx(&row.durable_tx_id, None);
                continue;
            }
            self.mcp().link_lease(
                tx_id,
                LeaseLink {
                    durable_tx_id: row.durable_tx_id.clone(),
                    agent_id: row.agent_id.clone(),
                    lease_ms: row.lease_ms,
                },
                lease.lease_expires_at_ms,
            );
            self.tx_opened();
            hydrated += 1;
        }
        Ok(hydrated)
    }
}

/// Crash-durable MCP transactions (Model 20, `models/durable_tx_restart.qnt`): explicit-id
/// `begin_tx`, persist-before-ack staging and crash hydration, each inside ONE critical section
/// of the runtime lock.
impl McpRuntime {
    /// Run a `begin_tx` message so the engine opens exactly `tx_id` (allocated from the repo's
    /// crash-durable sequence): reserve and begin under one hold of the server lock.
    fn begin_with_id(
        &self,
        adapter: &dyn LanguageAdapter,
        session_key: &str,
        msg: &Value,
        tx_id: u64,
        scope: sace_model::policy::CallerPolicyScope,
    ) -> Counted {
        let mut inner = self.lock();
        inner.server.reserve_next_tx_id(tx_id);
        self.run_locked_guarded(&mut inner, adapter, session_key, msg, None, scope)
    }

    /// [`Self::handle_tx_jsonrpc`] that, when the call succeeds and `tx_id` is still open,
    /// persists the resulting staged tx with `persist` BEFORE the lock is released, i.e. before
    /// the reply is acknowledged (`invAckedStageDurable`). A failed persist restores the tx as it
    /// was and turns the reply into an error: nothing unpersisted is ever acknowledged.
    fn handle_tx_jsonrpc_durable(
        &self,
        adapter: &dyn LanguageAdapter,
        session_key: &str,
        msg: &Value,
        tx_id: u64,
        scope: sace_model::policy::CallerPolicyScope,
        persist: &dyn Fn(&TxHandle) -> Result<(), String>,
    ) -> Result<Counted, TxBusy> {
        let mut inner = self.lock();
        if inner.committing.contains(&tx_id) || inner.mutating.contains(&tx_id) {
            return Err(TxBusy);
        }
        let checkpoint = inner.server.commit_engine().active_tx(tx_id).cloned();
        let (mut reply, before, after) =
            self.run_locked_guarded(&mut inner, adapter, session_key, msg, None, scope);
        if !reply.as_ref().is_some_and(tool_ok) {
            return Ok((reply, before, after));
        }
        let Some(staged) = inner.server.commit_engine().active_tx(tx_id).cloned() else {
            return Ok((reply, before, after));
        };
        if let Err(e) = persist(&staged) {
            if let Some(checkpoint) = checkpoint {
                // Best effort: a rebase moved the base, so its checkpoint cannot be restored.
                let _restored = inner.server.restore_detached_tx(checkpoint);
            }
            let id = msg.get("id").cloned().unwrap_or(Value::Null);
            let refusal = rpc_error(
                id,
                rpc_code::INTERNAL_ERROR,
                format!(
                    "tx {tx_id}: the staged change could not be persisted, so it was not applied: {e}"
                ),
            );
            return Ok((Some(refusal), before, after));
        }
        if msg["params"]["name"] == "rebase_tx" {
            let siblings = presence::active_sibling_summaries(&inner, tx_id);
            if !siblings.is_empty() {
                let extra = Map::from_iter([("active_siblings".into(), json!(siblings))]);
                reply = reply.map(|reply| with_result_fields(reply, extra));
            }
        }
        Ok((reply, before, after))
    }

    /// Re-open a durable copy of an open tx under its own id after a restart (its base
    /// snapshot is pinned first; an id already open is refused).
    fn hydrate_tx(&self, tx: TxHandle, session_key: &str) -> Result<u64, String> {
        let mut inner = self.lock();
        let mut store = self.store_lock();
        let containers = presence::staged_container_paths(&*store, &tx);
        let presence = presence::tx_presence(&tx, session_key, None, containers);
        let tx_id = inner.server.hydrate_tx(&mut *store, tx)?;
        inner.presence.insert(tx_id, presence);
        Ok(tx_id)
    }

    /// Release the deterministic engine snapshot pin of a tx that was expired during crash
    /// recovery without being re-opened in the engine.
    fn release_tx_pin(&self, tx_id: u64) {
        let inner = self.lock();
        let mut store = self.store_lock();
        sace_engine::ObjectStore::unpin(&mut *store, &inner.server.tx_pin_key(tx_id));
    }
}

#[cfg(test)]
mod tests {
    use super::{LeaseLink, ReaperTick};
    use crate::mcp_http::{McpBackend, rpc_code, tool_response};
    use crate::registry::{RegistryConfig, RepoHandle, RepoRegistry};
    use sace_engine::{Clock, SimClock};
    use sace_model::Snapshot;
    use serde_json::{Value, json};
    use std::path::PathBuf;
    use std::sync::Arc;

    const T0: u64 = 1_700_000_000_000;

    fn test_dir(name: &str) -> PathBuf {
        let dir = std::env::temp_dir()
            .join("sace-repo-backend-tests")
            .join(format!("{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        dir
    }

    /// A registry on a deterministic clock with one imported (empty) repo `r`.
    fn repo(name: &str) -> (Arc<SimClock>, RepoRegistry, Arc<RepoHandle>, PathBuf) {
        let dir = test_dir(name);
        let clock = Arc::new(SimClock::new(T0));
        let shared: Arc<dyn Clock> = clock.clone();
        let reg = RepoRegistry::open(RegistryConfig::new(&dir), shared).unwrap();
        reg.import_snapshot(
            reg.new_entry("r", None, Vec::new()).unwrap(),
            "seed",
            Snapshot::default(),
        )
        .unwrap();
        let handle = reg.open_or_get("r").unwrap();
        (clock, reg, handle, dir)
    }

    fn call(handle: &RepoHandle, tool: &str, args: &Value) -> Value {
        let msg = json!({
            "jsonrpc": "2.0", "id": 7, "method": "tools/call",
            "params": { "name": tool, "arguments": args },
        });
        handle.handle_jsonrpc("session-1", &msg).unwrap()
    }

    fn error_code(reply: &Value) -> Option<i64> {
        reply.pointer("/error/code").and_then(Value::as_i64)
    }

    /// `begin_tx` for `vm-1` with `lease_ms`; returns `(engine tx id, durable tx id)`.
    fn begin(handle: &RepoHandle, lease_ms: u64) -> (u64, String) {
        let reply = call(
            handle,
            "begin_tx",
            &json!({ "agent_id": "vm-1", "lease_ms": lease_ms }),
        );
        let resp = tool_response(&reply).unwrap();
        assert_eq!(resp["ok"], json!(true), "{resp}");
        let tx_id = resp["result"]["tx_id"].as_u64().unwrap();
        let durable = resp["result"]["lease"]["durable_tx_id"]
            .as_str()
            .unwrap()
            .to_string();
        assert_eq!(resp["result"]["lease"]["lease_ms"], json!(lease_ms));
        (tx_id, durable)
    }

    fn lease_deadline(handle: &RepoHandle, durable: &str) -> u64 {
        handle
            .tx_store()
            .list_active(None)
            .unwrap()
            .into_iter()
            .find(|m| m.tx_id == durable)
            .unwrap()
            .lease_expires_at_ms
    }

    #[test]
    fn mcp_lease_expiry_refuses_late_commit_then_reaper_tears_down_both_sides() {
        let (clock, _reg, h, dir) = repo("lease-expiry");
        let pins_before = h.store().stats().active_pins;
        let (tx_id, durable) = begin(&h, 100);
        assert_eq!(
            h.mcp_lease(tx_id),
            Some(LeaseLink {
                durable_tx_id: durable.clone(),
                agent_id: "vm-1".into(),
                lease_ms: 100,
            })
        );
        assert_eq!(lease_deadline(&h, &durable), T0 + 100);
        // Engine pin + durable pin, and the handle is busy (never LRU-evicted).
        assert_eq!(h.store().stats().active_pins, pins_before + 2);
        assert_eq!((h.mcp().open_tx_count(), h.active_txs()), (1, 1));

        // While more than half the lease is left, activity costs no SQLite write ...
        clock.advance(40);
        let _ = call(&h, "rebase_tx", &json!({ "tx_id": tx_id }));
        assert_eq!(lease_deadline(&h, &durable), T0 + 100);
        // ... past half-life the next tx-scoped call renews it (heartbeat on activity).
        clock.advance(20);
        let _ = call(&h, "rebase_tx", &json!({ "tx_id": tx_id }));
        assert_eq!(lease_deadline(&h, &durable), T0 + 60 + 100);

        // Lapsed but NOT yet reaped: the late commit is refused with the lease-expired code.
        clock.advance(150);
        let late = call(&h, "commit", &json!({ "tx_id": tx_id, "message": "late" }));
        assert_eq!(error_code(&late), Some(rpc_code::LEASE_EXPIRED), "{late}");
        assert_eq!(late.pointer("/error/data/http_status"), Some(&json!(410)));
        let late_write = call(
            &h,
            "write_symbol",
            &json!({ "tx_id": tx_id, "symbol_id": "x", "body": "y" }),
        );
        assert_eq!(error_code(&late_write), Some(rpc_code::LEASE_EXPIRED));
        assert_eq!(h.tx_store().list_active(None).unwrap().len(), 1);
        assert_eq!(h.mcp().open_tx_count(), 1, "the reaper owns the teardown");

        // One reaper tick releases the durable row AND aborts + unpins the engine tx.
        let tick = h.reaper_tick().unwrap();
        assert_eq!(
            tick,
            ReaperTick {
                leases_reaped: 1,
                mcp_txs_aborted: 1,
                live_leases: 0,
            }
        );
        assert!(h.tx_store().list_active(None).unwrap().is_empty());
        assert_eq!((h.mcp().open_tx_count(), h.active_txs()), (0, 0));
        assert_eq!(h.store().stats().active_pins, pins_before, "no pin leaks");
        assert_eq!(h.mcp_lease(tx_id), None);
        // Idempotent: a second tick has nothing left to do.
        assert_eq!(h.reaper_tick().unwrap(), ReaperTick::default());
        drop(h);
        let _ = std::fs::remove_dir_all(dir);
    }

    #[test]
    fn abort_and_out_of_band_row_deletion_close_both_sides() {
        let (clock, _reg, h, dir) = repo("lease-abort");
        let pins_before = h.store().stats().active_pins;

        // `abort` over MCP deletes the durable row too.
        let (tx_id, _durable) = begin(&h, 10_000);
        let aborted = call(&h, "abort", &json!({ "tx_id": tx_id }));
        assert_eq!(tool_response(&aborted).unwrap()["ok"], json!(true));
        assert!(h.tx_store().list_active(None).unwrap().is_empty());
        assert_eq!(h.store().stats().active_pins, pins_before);
        assert_eq!(h.active_txs(), 0);

        // A row deleted behind MCP's back (REST `DELETE /tx/{id}`, another reaper): the next
        // call is refused, and the reaper reconciles the orphaned engine tx.
        let (tx_id, durable) = begin(&h, 10_000);
        h.tx_store().abort_tx(&durable, "vm-1").unwrap();
        clock.advance(6_000); // past half-life: the next call re-checks the row
        let refused = call(&h, "rebase_tx", &json!({ "tx_id": tx_id }));
        assert_eq!(error_code(&refused), Some(rpc_code::LEASE_EXPIRED));
        let tick = h.reaper_tick().unwrap();
        assert_eq!((tick.leases_reaped, tick.mcp_txs_aborted), (0, 1));
        assert_eq!((h.mcp().open_tx_count(), h.active_txs()), (0, 0));
        assert_eq!(h.store().stats().active_pins, pins_before);

        // Invalid lease lengths are refused before any tx is opened.
        for bad in [
            json!(0),
            json!("soon"),
            json!(crate::tx_store::MAX_LEASE_MS + 1),
        ] {
            let reply = call(
                &h,
                "begin_tx",
                &json!({ "agent_id": "vm-1", "lease_ms": bad }),
            );
            assert_eq!(
                error_code(&reply),
                Some(rpc_code::INVALID_PARAMS),
                "{reply}"
            );
        }
        assert_eq!(h.mcp().open_tx_count(), 0);
        drop(h);
        let _ = std::fs::remove_dir_all(dir);
    }

    #[test]
    fn calls_on_a_committing_tx_are_refused_busy() {
        let (_clock, _reg, h, dir) = repo("lease-busy");
        let (tx_id, _durable) = begin(&h, 10_000);
        let (guard, snapshot) = h.mcp().begin_commit(tx_id).unwrap();
        assert_eq!(snapshot.map(|tx| tx.tx_id), Some(tx_id));
        for tool in ["write_symbol", "commit", "abort"] {
            let reply = call(
                &h,
                tool,
                &json!({ "tx_id": tx_id, "symbol_id": "x", "body": "y" }),
            );
            assert_eq!(
                error_code(&reply),
                Some(rpc_code::TX_BUSY),
                "{tool}: {reply}"
            );
        }
        // The reaper never tears down a tx mid-commit, even when its row is gone.
        let durable = h.mcp_lease(tx_id).unwrap().durable_tx_id;
        h.tx_store().abort_tx(&durable, "vm-1").unwrap();
        assert_eq!(h.reaper_tick().unwrap().mcp_txs_aborted, 0);
        assert_eq!(h.mcp().open_tx_count(), 1);
        drop(guard);
        assert_eq!(h.reaper_tick().unwrap().mcp_txs_aborted, 1);
        assert_eq!(h.mcp().open_tx_count(), 0);
        drop(h);
        let _ = std::fs::remove_dir_all(dir);
    }
}

/// Issue #81: tx-free reads on the pooled read path (no server lock, no writer connection),
/// shared per-session warning cursors, and reply parity with the stateful path.
#[cfg(test)]
mod read_pool_tests {
    use super::{ToolCall, is_pooled_read, pooled_reads::PooledReads, registered_tools};
    use crate::mcp_http::{McpBackend, tool_response};
    use crate::registry::{RegistryConfig, RepoHandle, RepoRegistry};
    use sace_engine::{Clock, ObjectStore, SimClock};
    use sace_mcp::tool_registry::ToolDescriptor;
    use sace_model::{
        Commit, Container, Contract, DependencyEdge, EdgeKind, Snapshot, SymbolVersion,
    };
    use sace_store_sqlite::SqliteStore;
    use serde_json::{Value, json};
    use std::collections::{BTreeMap, BTreeSet};
    use std::path::{Path, PathBuf};
    use std::sync::Arc;
    use std::sync::mpsc;
    use std::time::Duration;

    /// Readers racing the held writer lock (the issue asks for 16+).
    const READERS: usize = 24;

    fn sym(id: &str, ctr: &str, body: &str, calls: &[&str]) -> SymbolVersion {
        let mut sv = SymbolVersion {
            symbol_id: id.into(),
            alive: true,
            language: "test".into(),
            kind: "function".into(),
            display_name: id.into(),
            namespace: "value".into(),
            container_id: ctr.into(),
            parent_id: None,
            visibility: "pub".into(),
            body: body.into(),
            doc: format!("{id} helper"),
            contract: Contract::new("test", format!("fn {id}()")),
            refs: calls
                .iter()
                .map(|to| DependencyEdge {
                    to: (*to).to_string(),
                    kind: EdgeKind::Calls,
                })
                .collect(),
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
        sv
    }

    /// `alpha` called by `beta` (same file) and `gamma` (another file).
    fn seed_snapshot() -> Snapshot {
        let syms = [
            sym("alpha", "ctr_a", "fn alpha() {}", &[]),
            sym("beta", "ctr_a", "fn beta() { alpha() }", &["alpha"]),
            sym("gamma", "ctr_b", "fn gamma() { alpha() }", &["alpha"]),
        ];
        let mut containers = BTreeMap::new();
        for (cid, path) in [("ctr_a", "src/a.test"), ("ctr_b", "src/b.test")] {
            let mut ctr = Container::new(cid, "test", "module", path, false);
            ctr.members = syms
                .iter()
                .filter(|sv| sv.container_id == cid)
                .map(|sv| sv.symbol_id.clone())
                .collect();
            ctr.rehash();
            containers.insert(cid.to_string(), ctr);
        }
        let symbols = syms
            .into_iter()
            .map(|sv| (sv.symbol_id.clone(), sv))
            .collect();
        Snapshot::from_maps(symbols, containers)
    }

    fn seeded(name: &str) -> (RepoRegistry, Arc<RepoHandle>, PathBuf) {
        let dir = std::env::temp_dir()
            .join("sace-read-pool-tests")
            .join(format!("{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let clock: Arc<dyn Clock> = Arc::new(SimClock::new(1_700_000_000_000));
        let reg = RepoRegistry::open(RegistryConfig::new(&dir), clock).unwrap();
        reg.import_snapshot(
            reg.new_entry("r", None, Vec::new()).unwrap(),
            "seed",
            seed_snapshot(),
        )
        .unwrap();
        let handle = reg.open_or_get("r").unwrap();
        (reg, handle, dir)
    }

    fn msg(tool: &str, args: &Value) -> Value {
        json!({
            "jsonrpc": "2.0", "id": 9, "method": "tools/call",
            "params": { "name": tool, "arguments": args },
        })
    }

    fn call_as(handle: &RepoHandle, session: &str, tool: &str, args: &Value) -> Value {
        handle.handle_jsonrpc(session, &msg(tool, args)).unwrap()
    }

    /// The `ToolResponse` of a reply, asserting the call succeeded without any `SQLite`
    /// contention leaking into it.
    fn ok_response(tool: &str, reply: &Value) -> Value {
        let text = reply.to_string().to_lowercase();
        assert!(
            !text.contains("database is locked") && !text.contains("sqlite_busy"),
            "{tool}: {reply}"
        );
        let resp = tool_response(reply).unwrap_or_else(|| panic!("{tool}: {reply}"));
        assert_eq!(resp["ok"], json!(true), "{tool}: {resp}");
        resp
    }

    /// Another agent's commit, landed through its OWN writer connection: `symbol`'s body
    /// becomes `body` on `main`.
    fn external_commit(db: &Path, symbol: &str, body: &str) {
        let mut writer = SqliteStore::open(db, 4).unwrap();
        let head = writer.get_commit(&writer.get_ref("main").unwrap()).unwrap();
        let snap = writer.get_snapshot(&head.snapshot_id).unwrap();
        let mut symbols = snap.symbols.clone();
        let sv = symbols.get_mut(symbol).unwrap();
        sv.body = body.to_string();
        sv.rehash();
        let next = Snapshot::from_maps(symbols, snap.containers.clone());
        let commit = Commit::new(
            vec![head.commit_id.clone()],
            next.snapshot_id.clone(),
            "other-agent",
            head.seq + 1,
            BTreeSet::from([symbol.to_string()]),
        );
        sace_engine::store::commit_snapshot_onto(
            &mut writer,
            "main",
            Some((&head, &snap)),
            next,
            commit,
        )
        .unwrap();
    }

    /// One reader's tx-free calls (every one takes the pooled read path).
    fn reader_calls() -> Vec<(&'static str, Value)> {
        vec![
            ("read_symbol", json!({ "symbol_id": "alpha" })),
            ("search_symbols", json!({ "query": "alp" })),
            (
                "search_symbols",
                json!({ "query": "alpha helper", "mode": "semantic" }),
            ),
            ("log_commits", json!({ "limit": 5 })),
            ("callers", json!({ "symbol_id": "alpha" })),
            ("grep_graph", json!({ "pattern": "alpha" })),
            ("list_containers", json!({})),
            ("head", json!({ "tx_id": null })),
        ]
    }

    #[test]
    fn pooled_reads_finish_while_a_stateful_call_holds_the_server_lock_and_writer() {
        let (_reg, h, dir) = seeded("parallel");
        let db = h.entry().db_path.clone();
        let calls = reader_calls();
        let (sent, received) = mpsc::channel();
        std::thread::scope(|scope| {
            // A stateful call in flight: the server lock AND the runtime's one writer
            // connection are held until every pooled read below has answered. (Inside the
            // scope closure, so a failed assertion releases them before the scope joins.)
            let inner = h.mcp().lock();
            let writer = h.mcp().store_lock();
            // Meanwhile another agent commits 8 times through its own writer connection.
            let committer = scope.spawn(|| {
                for i in 0..8 {
                    external_commit(
                        &db,
                        "gamma",
                        &format!("fn gamma() {{ alpha(); /* {i} */ }}"),
                    );
                }
            });
            for reader in 0..READERS {
                let sent = sent.clone();
                let (h, calls) = (&h, &calls);
                scope.spawn(move || {
                    // Every 4th reader shares ONE session (parallel calls on one MCP session).
                    let session = if reader % 4 == 0 {
                        "shared-session".to_string()
                    } else {
                        format!("reader-{reader}")
                    };
                    for (tool, args) in calls {
                        let reply = call_as(h, &session, tool, args);
                        if sent.send((*tool, reply)).is_err() {
                            return;
                        }
                    }
                });
            }
            drop(sent);
            for _ in 0..READERS * calls.len() {
                let (tool, reply) = received
                    .recv_timeout(Duration::from_mins(2))
                    .expect("a tx-free read blocked behind the held server lock / writer");
                let resp = ok_response(tool, &reply);
                if tool == "read_symbol" {
                    assert_eq!(resp["result"]["symbol"]["body"], json!("fn alpha() {}"));
                }
            }
            committer.join().unwrap();
            drop(writer);
            drop(inner);
        });
        // Every external commit landed, and pooled reads see the newest one at once.
        let log = ok_response(
            "log_commits",
            &call_as(&h, "late", "log_commits", &json!({})),
        );
        assert_eq!(log["result"]["commits"].as_array().map(Vec::len), Some(9));
        let gamma = ok_response(
            "read_symbol",
            &call_as(&h, "late", "read_symbol", &json!({ "symbol_id": "gamma" })),
        );
        assert_eq!(
            gamma["result"]["symbol"]["body"],
            json!("fn gamma() { alpha(); /* 7 */ }")
        );
        drop(h);
        let _ = std::fs::remove_dir_all(dir);
    }

    #[test]
    fn tx_scoped_reads_stay_on_the_stateful_path() {
        let (_reg, h, dir) = seeded("tx-reads");
        let begun = ok_response(
            "begin_tx",
            &call_as(&h, "s", "begin_tx", &json!({ "agent_id": "vm-1" })),
        );
        let tx_id = begun["result"]["tx_id"].as_u64().unwrap();
        let read = json!({ "symbol_id": "alpha", "tx_id": tx_id });
        let (sent, received) = mpsc::channel();
        std::thread::scope(|scope| {
            let inner = h.mcp().lock();
            let (h, read) = (&h, &read);
            scope.spawn(move || {
                let _ = sent.send(call_as(h, "s", "read_symbol", read));
            });
            // The tx read needs the stateful server: it waits for the held lock ...
            assert!(received.recv_timeout(Duration::from_millis(300)).is_err());
            drop(inner);
            // ... and answers from the tx once it is released.
            let reply = received.recv_timeout(Duration::from_mins(1)).unwrap();
            let resp = ok_response("read_symbol", &reply);
            assert_eq!(resp["result"]["symbol"]["symbol_id"], json!("alpha"));
        });
        ok_response(
            "abort",
            &call_as(&h, "s", "abort", &json!({ "tx_id": tx_id })),
        );
        drop(h);
        let _ = std::fs::remove_dir_all(dir);
    }

    fn shown(resp: &Value) -> Vec<String> {
        resp.get("warnings")
            .and_then(|w| w.get("shown"))
            .and_then(Value::as_array)
            .map(|arr| {
                arr.iter()
                    .map(|w| w["symbol_id"].as_str().unwrap().to_string())
                    .collect()
            })
            .unwrap_or_default()
    }

    #[test]
    fn one_warning_cursor_per_session_spans_pooled_and_stateful_calls() {
        let (_reg, h, dir) = seeded("warnings");
        let db = h.entry().db_path.clone();
        // A pooled read records `alpha` in session `s`'s cursor ...
        let read = ok_response(
            "read_symbol",
            &call_as(&h, "s", "read_symbol", &json!({ "symbol_id": "alpha" })),
        );
        assert!(shown(&read).is_empty());
        external_commit(&db, "alpha", "fn alpha() { /* v2 */ }");
        // ... so the session's next STATEFUL call (begin_tx) delivers the stale warning once.
        let begun = ok_response(
            "begin_tx",
            &call_as(&h, "s", "begin_tx", &json!({ "agent_id": "vm-1" })),
        );
        assert_eq!(shown(&begun), ["alpha"]);
        assert!(begun["result"].get("active_siblings").is_none(), "{begun}");
        let tx_id = begun["result"]["tx_id"].as_u64().unwrap();
        let again = ok_response("head", &call_as(&h, "s", "head", &json!({})));
        assert!(shown(&again).is_empty(), "delivered once: {again}");
        // Reverse: a tx-scoped (stateful) read of `beta` records it; the next POOLED call of
        // the session warns after another agent changes `beta`. Other sessions never do.
        ok_response(
            "read_symbol",
            &call_as(
                &h,
                "s",
                "read_symbol",
                &json!({ "symbol_id": "beta", "tx_id": tx_id }),
            ),
        );
        external_commit(&db, "beta", "fn beta() { alpha(); alpha() }");
        let log = ok_response("log_commits", &call_as(&h, "s", "log_commits", &json!({})));
        assert_eq!(shown(&log), ["beta"]);
        let other = ok_response("log_commits", &call_as(&h, "t", "log_commits", &json!({})));
        assert!(shown(&other).is_empty());
        ok_response(
            "abort",
            &call_as(&h, "s", "abort", &json!({ "tx_id": tx_id })),
        );
        drop(h);
        let _ = std::fs::remove_dir_all(dir);
    }

    fn batch_discovery_reader_calls() -> [(&'static str, Value); 4] {
        [
            (
                "search_symbols",
                json!({ "queries": ["alp", "alpha", "gamma"], "limit": 2 }),
            ),
            (
                "search_symbols",
                json!({ "queries": ["alpha", "gamma"], "mode": "hybrid", "include_deps": true }),
            ),
            (
                "grep_graph",
                json!({ "patterns": ["alpha", "gamma"], "max_matches_per_pattern": 1 }),
            ),
            (
                "read_container",
                json!({ "paths": ["src/a.test", "missing.test"], "bodies": true }),
            ),
        ]
    }

    #[test]
    fn pooled_replies_match_the_stateful_path_byte_for_byte() {
        let (_reg, h, dir) = seeded("parity");
        external_commit(
            &h.entry().db_path.clone(),
            "gamma",
            "fn gamma() { alpha(); }",
        );
        let head = ok_response("head", &call_as(&h, "x", "head", &json!({})));
        let head_commit = head["result"]["commit_id"].clone();
        let cases = [
            ("head", json!({})),
            ("head", json!({ "ref": "no-such-ref" })),
            ("list_containers", json!({ "prefix": "src/" })),
            ("search_symbols", json!({ "query": "a" })),
            (
                "search_symbols",
                json!({ "query": "alpha helper", "mode": "semantic" }),
            ),
            (
                "search_symbols",
                json!({ "query": "gamma", "mode": "hybrid" }),
            ),
            ("grep_graph", json!({ "pattern": "alpha" })),
            ("read_symbol", json!({ "symbol_id": "beta" })),
            ("read_symbol", json!({ "symbol_id": "missing" })),
            (
                "read_symbols",
                json!({ "symbol_ids": ["alpha", "beta", "missing"], "include_outline": true, "include_deps": true, "include_imports": true }),
            ),
            (
                "read_neighborhood",
                json!({ "symbol_ids": ["alpha", "beta", "missing"], "caller_depth": 2 }),
            ),
            ("read_container", json!({ "path": "src/a.test" })),
            (
                "read_container",
                json!({ "path": "src/a.test", "bodies": true }),
            ),
            ("callers", json!({ "symbol_id": "alpha" })),
            ("read_dependency", json!({ "symbol_id": "dep:none" })),
            ("log_commits", json!({ "limit": 3 })),
            ("commit_info", json!({})),
            ("diff_refs", json!({ "commit_id": head_commit })),
            ("list_branches", json!({})),
            ("find_impacted_tests", json!({ "symbol_ids": ["alpha"] })),
            ("preview_merge", json!({ "commits": [head_commit] })),
            ("graph_health", json!({})),
            ("graph_health", json!({ "top": 1, "ref": "no-such-ref" })),
            ("list_unresolved", json!({})),
            (
                "list_unresolved",
                json!({ "path_prefix": "src/", "limit": 1, "language": "rust" }),
            ),
        ];
        let mut covered = BTreeSet::new();
        let batch_cases = batch_discovery_reader_calls();
        for (i, (tool, args)) in cases.iter().chain(&batch_cases).enumerate() {
            let request = msg(tool, args);
            assert!(
                is_pooled_read(&ToolCall::parse(&request).unwrap()),
                "{tool}"
            );
            covered.insert(*tool);
            // Fresh sessions on both sides: identical (empty) cursors.
            let pooled = h.handle_jsonrpc(&format!("pooled-{i}"), &request).unwrap();
            if i >= cases.len() {
                let _ = ok_response(tool, &pooled);
            }
            let (stateful, _, _) = h.mcp().dispatch_runtime_rpc(
                h.adapter().as_ref(),
                &format!("stateful-{i}"),
                &request,
            );
            assert_eq!(Some(pooled), stateful, "{tool} {args}");
        }
        assert_eq!(
            covered,
            registered_tools(ToolDescriptor::pooled_read)
                .into_iter()
                .collect()
        );
        // #39's audit tools really answer on the pooled path (not merely identical errors).
        for tool in ["graph_health", "list_unresolved"] {
            let request = msg(tool, &json!({}));
            assert!(
                is_pooled_read(&ToolCall::parse(&request).unwrap()),
                "{tool}"
            );
            let resp = ok_response(tool, &call_as(&h, "audit", tool, &json!({})));
            assert!(resp["result"].is_object(), "{tool}: {resp}");
        }
        // No `arguments` at all: both paths default them to `{}`.
        let bare = json!({ "jsonrpc": "2.0", "id": "b", "method": "tools/call",
                           "params": { "name": "log_commits" } });
        let pooled = h.handle_jsonrpc("bare-1", &bare);
        let (stateful, _, _) = h
            .mcp()
            .dispatch_runtime_rpc(h.adapter().as_ref(), "bare-2", &bare);
        assert_eq!(pooled, stateful);
        drop(h);
        let _ = std::fs::remove_dir_all(dir);
    }

    #[test]
    fn only_tx_free_read_tools_are_routed_to_the_pool() {
        for (tool, args, pooled) in [
            ("read_symbol", json!({ "symbol_id": "a" }), true),
            (
                "read_symbol",
                json!({ "symbol_id": "a", "tx_id": null }),
                true,
            ),
            (
                "read_symbol",
                json!({ "symbol_id": "a", "tx_id": 4 }),
                false,
            ),
            (
                "read_symbol",
                json!({ "symbol_id": "a", "tx_id": "4" }),
                false,
            ),
            ("callers", json!({ "symbol_id": "a", "tx_id": 4 }), false),
            ("find_impacted_tests", json!({ "tx_id": 4 }), false),
            ("graph_health", json!({}), true),
            ("list_unresolved", json!({ "tx_id": null }), true),
            ("list_unresolved", json!({ "tx_id": 4 }), false),
            ("write_symbol", json!({ "symbol_id": "a" }), false),
            ("begin_tx", json!({}), false),
            ("gc_sweep", json!({}), false),
            ("export_git", json!({ "out_dir": "x" }), false),
            ("merge_branches", json!({ "commits": [] }), false),
            ("run_tests", json!({ "command": "true" }), false),
        ] {
            let request = msg(tool, &args);
            let call = ToolCall::parse(&request).unwrap();
            assert_eq!(is_pooled_read(&call), pooled, "{tool} {args}");
        }
    }

    #[test]
    fn pooled_store_view_refuses_every_write() {
        let store = SqliteStore::open_in_memory(2).unwrap();
        let mut view = PooledReads(&store);
        let snap = seed_snapshot();
        assert!(view.put_snapshot(snap.clone()).is_err());
        assert!(
            view.put_commit(Commit::new(
                Vec::new(),
                snap.snapshot_id.clone(),
                "a",
                1,
                BTreeSet::new()
            ))
            .is_err()
        );
        assert!(view.cas_ref("main", None, "c".into()).is_err());
        assert!(view.delete_ref("main").is_err());
        assert!(view.pin_snapshot("p", snap.snapshot_id.clone()).is_err());
        assert!(view.narrow_pin("p", snap.snapshot_id.clone()).is_err());
        assert!(view.record_git_sha("abc1234", "c").is_err());
        assert!(
            view.record_git_ref_cursor("origin-main", "abc1234", "c")
                .is_err()
        );
        assert!(
            view.commit_git_sync(
                sace_engine::GitSyncLanding::Ref {
                    ref_name: "origin-main",
                    expected: None,
                    commit_id: "c",
                },
                "abc1234",
            )
            .is_err()
        );
        assert!(view.record_runtime_edges(&[]).is_err());
        assert_eq!(view.gc_sweep(), 0);
        view.unpin("p");
        assert!(store.list_refs().is_empty(), "nothing reached the store");
    }

    /// Tripwire: every `ObjectStore` method (defaulted ones included) is forwarded by
    /// `PooledReads`, so a trait method added later cannot silently fall back to its default.
    #[test]
    fn pooled_store_view_forwards_every_trait_method() {
        let engine = include_str!("../../sace-engine/src/store.rs");
        let start = engine.find("pub trait ObjectStore").unwrap();
        let end = start + engine[start..].find("\n}\n").unwrap();
        let this = include_str!("repo_backend.rs");
        let view_start = this.find("impl ObjectStore for PooledReads").unwrap();
        let view = &this[view_start..];
        let mut methods = 0;
        for line in engine[start..end].lines() {
            if let Some(rest) = line.strip_prefix("    fn ") {
                let name: String = rest
                    .chars()
                    .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                    .collect();
                methods += 1;
                assert!(
                    view.contains(&format!("    fn {name}(")),
                    "PooledReads must forward ObjectStore::{name}"
                );
            }
        }
        assert!(methods >= 40, "{methods}");
    }

    #[test]
    fn export_git_runs_off_the_server_lock_one_export_at_a_time() {
        let (_reg, h, dir) = seeded("export");
        let out = dir.join("export-out");
        let export = json!({ "out_dir": out.to_string_lossy() });
        let (sent, received) = mpsc::channel();
        std::thread::scope(|scope| {
            // A stateful call holds the server lock and the writer: the export still answers.
            let inner = h.mcp().lock();
            let writer = h.mcp().store_lock();
            let sent_first = sent.clone();
            let (hr, export_ref) = (&h, &export);
            scope.spawn(move || {
                let _ = sent_first.send(call_as(hr, "admin", "export_git", export_ref));
            });
            let pooled = received
                .recv_timeout(Duration::from_mins(1))
                .expect("export_git blocked behind the held server lock / writer");
            drop(writer);
            drop(inner);
            // Same reply as the stateful path gives (fresh sessions, same out_dir).
            let (stateful, _, _) = h.mcp().dispatch_runtime_rpc(
                h.adapter().as_ref(),
                "admin-stateful",
                &msg("export_git", &export),
            );
            let pooled_text = tool_response(&pooled).unwrap();
            assert_eq!(Some(pooled_text), stateful.as_ref().and_then(tool_response));
            // While one export runs (its slot is held), a second export queues ...
            let slot = h.mcp().export_slot();
            scope.spawn(move || {
                let _ = sent.send(call_as(hr, "admin-2", "export_git", export_ref));
            });
            assert!(received.recv_timeout(Duration::from_millis(300)).is_err());
            // ... but reads of every session do not.
            ok_response(
                "read_symbol",
                &call_as(
                    &h,
                    "reader",
                    "read_symbol",
                    &json!({ "symbol_id": "alpha" }),
                ),
            );
            drop(slot);
            received.recv_timeout(Duration::from_mins(1)).unwrap();
        });
        drop(h);
        let _ = std::fs::remove_dir_all(dir);
    }

    /// Issue #64: tx-scoped reads, staging calls and `preview_tx` run detached from the
    /// runtime's server lock and writer connection; slow adapter work runs on a compiler-pool
    /// worker; the same tx is staged by one call at a time.
    mod detached_tx {
        use super::super::{MCP_MAX_IDLE_READERS, MCP_MAX_RETRIES, registered_tools};
        use super::{call_as, ok_response, seed_snapshot};
        use crate::compiler_pool::CompilerPoolConfig;
        use crate::mcp_http::{rpc_code, tool_response};
        use crate::registry::{LiveRouters, RegistryConfig, RepoHandle, RepoRegistry};
        use sace_engine::{Clock, CompatClass, LanguageAdapter, SimClock, SoundnessMode};
        use sace_mcp::tool_registry::ToolDescriptor;
        use sace_model::{
            ContainerId, Contract, DependencyEdge, Diagnostic, ProjectedContainer, Snapshot,
            SymbolId, SymbolVersion,
        };
        use serde_json::{Value, json};
        use std::collections::{BTreeMap, BTreeSet};
        use std::path::PathBuf;
        use std::sync::atomic::{AtomicBool, Ordering};
        use std::sync::{Arc, Condvar, Mutex, mpsc};
        use std::time::Duration;

        /// Bound on waiting for a gated call to be entered (or a reply to arrive).
        const PATIENCE: Duration = Duration::from_mins(1);
        /// Hang guard of a call that must never wait for another agent's held adapter call:
        /// half the gate's own bound (~[`PATIENCE`]), so a call queued behind the held one can
        /// only answer after this guard has failed the test. Never a performance budget.
        const UNBLOCKED: Duration = Duration::from_secs(30);

        /// Holds every gated adapter call until the test opens it.
        #[derive(Default)]
        struct Gate {
            open: Mutex<bool>,
            opened: Condvar,
            validation_only: AtomicBool,
        }

        impl Gate {
            fn wait(&self) {
                // Bounded (~PATIENCE) without reading a clock: 20 ms waits.
                let mut open = self.open.lock().unwrap();
                for _ in 0..PATIENCE.as_millis() / 20 {
                    if *open {
                        break;
                    }
                    open = self
                        .opened
                        .wait_timeout(open, Duration::from_millis(20))
                        .unwrap()
                        .0;
                }
            }

            fn release(&self) {
                *self.open.lock().unwrap() = true;
                self.opened.notify_all();
            }

            /// Hold every LATER gated call again.
            fn close(&self) {
                *self.open.lock().unwrap() = false;
            }
        }

        enum CommitValidation {
            Paused(mpsc::Sender<()>),
            Finished(Value),
        }

        /// A slow adapter instance: `analyze_symbol` and `validate_scoped` report
        /// `(instance, method)` on `entered`, then block until the gate opens, holding this
        /// instance's `pipe` (one call at a time, like one stdio sidecar).
        struct GatedAdapter {
            name: String,
            gate: Arc<Gate>,
            entered: Mutex<mpsc::Sender<(String, &'static str)>>,
            pipe: Mutex<()>,
            commit_validation: Option<mpsc::Sender<CommitValidation>>,
        }

        impl GatedAdapter {
            fn hold(&self, method: &'static str) {
                let _pipe = self.pipe.lock().unwrap();
                let _ = self
                    .entered
                    .lock()
                    .unwrap()
                    .send((self.name.clone(), method));
                self.gate.wait();
            }
        }

        impl LanguageAdapter for GatedAdapter {
            fn language(&self) -> &'static str {
                "test"
            }
            fn soundness_mode(&self) -> SoundnessMode {
                SoundnessMode::StaticSound
            }
            fn compute_derived_writes(
                &self,
                _snapshot: &Snapshot,
                _writes: &BTreeMap<SymbolId, SymbolVersion>,
            ) -> BTreeMap<SymbolId, SymbolVersion> {
                BTreeMap::new()
            }
            fn classify_compat(&self, old: &Contract, new: &Contract) -> CompatClass {
                if old.contract_hash == new.contract_hash {
                    CompatClass::Identical
                } else {
                    CompatClass::Breaking
                }
            }
            fn impacted(&self, _snapshot: &Snapshot, _target: &SymbolId) -> BTreeSet<SymbolId> {
                BTreeSet::new()
            }
            fn validate_scoped(
                &self,
                overlay: &Snapshot,
                to_check: &BTreeSet<SymbolId>,
            ) -> Result<(), Vec<Diagnostic>> {
                if let Some(events) = &self.commit_validation {
                    if self.name.starts_with("worker-")
                        && to_check.contains("beta")
                        && overlay
                            .symbols
                            .get("beta")
                            .is_some_and(|symbol| symbol.body.contains("hold validation"))
                    {
                        let (resume, held) = mpsc::channel();
                        if events.send(CommitValidation::Paused(resume)).is_ok() {
                            let _ = held.recv_timeout(PATIENCE);
                        }
                    }
                } else {
                    self.hold("validate_scoped");
                }
                Ok(())
            }
            fn project_container(
                &self,
                _snapshot: &Snapshot,
                _container_id: &ContainerId,
            ) -> Result<ProjectedContainer, String> {
                Err("projection unsupported by the gated test adapter".into())
            }
            fn analyze_symbol(
                &self,
                _overlay: &Snapshot,
                symbol: &SymbolVersion,
            ) -> Result<(BTreeSet<DependencyEdge>, Contract), String> {
                let contract = if self.commit_validation.is_some() {
                    if symbol.symbol_id == "alpha" {
                        // Editing alpha changes the dependency face checked by beta.
                        Contract::new("test", symbol.body.clone())
                    } else {
                        symbol.contract.clone()
                    }
                } else {
                    if !self.gate.validation_only.load(Ordering::Relaxed) {
                        self.hold("analyze_symbol");
                    }
                    symbol.contract.clone()
                };
                Ok((symbol.refs.clone(), contract))
            }
            /// Held like a slow Rust plan over a huge workspace (#281); plans nothing.
            fn plan_move_containers(
                &self,
                _snapshot: &Snapshot,
                _moves: &[sace_engine::ContainerMoveRequest],
            ) -> Result<sace_engine::MovePlan, String> {
                self.hold("plan_move_containers");
                Ok(sace_engine::MovePlan::default())
            }
            /// One whole-file symbol per path, so `write_file` stages on the detached path.
            fn import_files(
                &self,
                repo_root: &str,
                rel_paths: &[String],
            ) -> Result<Snapshot, String> {
                let mut symbols = BTreeMap::new();
                let mut containers = BTreeMap::new();
                for path in rel_paths {
                    let file = std::path::Path::new(repo_root).join(path);
                    let body = std::fs::read_to_string(file).map_err(|e| e.to_string())?;
                    let slug = path.replace(['/', '.'], "_");
                    let (cid, sid) = (format!("ctr_{slug}"), format!("sym_{slug}"));
                    let mut ctr = sace_model::Container::new(&cid, "test", "module", path, false);
                    ctr.members = vec![sid.clone()];
                    ctr.rehash();
                    symbols.insert(sid.clone(), super::sym(&sid, &cid, &body, &[]));
                    containers.insert(cid, ctr);
                }
                Ok(Snapshot::from_maps(symbols, containers))
            }
        }

        /// A seeded repo whose guard and pool workers are distinct [`GatedAdapter`]s sharing
        /// one gate.
        struct Gated {
            _reg: RepoRegistry,
            h: Arc<RepoHandle>,
            dir: PathBuf,
            gate: Arc<Gate>,
            entered: mpsc::Receiver<(String, &'static str)>,
            rt: tokio::runtime::Runtime,
        }

        impl Drop for Gated {
            fn drop(&mut self) {
                self.gate.release();
                let _ = std::fs::remove_dir_all(&self.dir);
            }
        }

        impl Gated {
            fn open(name: &str, compiler: CompilerPoolConfig) -> Self {
                Self::open_with_adapter(name, compiler, None)
            }

            fn open_with_adapter(
                name: &str,
                compiler: CompilerPoolConfig,
                commit_validation: Option<&mpsc::Sender<CommitValidation>>,
            ) -> Self {
                let dir = std::env::temp_dir()
                    .join("sace-detached-tx-tests")
                    .join(format!("{name}-{}", std::process::id()));
                let _ = std::fs::remove_dir_all(&dir);
                std::fs::create_dir_all(&dir).unwrap();
                let clock: Arc<dyn Clock> = Arc::new(SimClock::new(1_700_000_000_000));
                let mut config = RegistryConfig::new(&dir);
                config.compiler = compiler;
                let reg = RepoRegistry::open(config, clock).unwrap();
                reg.import_snapshot(
                    reg.new_entry("r", None, Vec::new()).unwrap(),
                    "seed",
                    seed_snapshot(),
                )
                .unwrap();
                let h = reg.open_or_get("r").unwrap();
                let gate = Arc::new(Gate::default());
                let (sent, entered) = mpsc::channel();
                let adapter = |name: String| -> Arc<dyn LanguageAdapter> {
                    Arc::new(GatedAdapter {
                        name,
                        gate: Arc::clone(&gate),
                        entered: Mutex::new(sent.clone()),
                        pipe: Mutex::new(()),
                        commit_validation: commit_validation.cloned(),
                    })
                };
                let workers = (0..h.worker_count())
                    .map(|i| adapter(format!("worker-{i}")))
                    .collect();
                h.install_routers(
                    LiveRouters {
                        guard: adapter("guard".into()),
                        fast: adapter("fast".into()),
                        workers,
                    },
                    h.adapter_specs(),
                );
                let rt = tokio::runtime::Builder::new_multi_thread()
                    .worker_threads(2)
                    .enable_all()
                    .build()
                    .unwrap();
                Self {
                    _reg: reg,
                    h,
                    dir,
                    gate,
                    entered,
                    rt,
                }
            }

            /// `(instance, method)` of the next gated adapter call.
            fn next_entered(&self) -> (String, &'static str) {
                self.entered
                    .recv_timeout(PATIENCE)
                    .expect("no gated adapter call was entered")
            }

            fn begin(&self, session: &str) -> u64 {
                self.begin_on(session, "main")
            }

            fn begin_on(&self, session: &str, target_ref: &str) -> u64 {
                let begun = ok_response(
                    "begin_tx",
                    &call_as(
                        &self.h,
                        session,
                        "begin_tx",
                        &json!({ "agent_id": session, "ref": target_ref }),
                    ),
                );
                begun["result"]["tx_id"].as_u64().unwrap()
            }

            fn write(&self, session: &str, tx_id: u64, symbol_id: &str, body: &str) {
                ok_response(
                    "write_symbol",
                    &call_as(
                        &self.h,
                        session,
                        "write_symbol",
                        &json!({ "tx_id": tx_id, "symbol_id": symbol_id, "body": body }),
                    ),
                );
            }

            /// Run `tool` on another thread (inside the Tokio runtime's context, like the HTTP
            /// transport's `spawn_blocking` workers); its reply arrives on the receiver.
            fn spawn_call<'scope>(
                &self,
                scope: &'scope std::thread::Scope<'scope, '_>,
                session: &'static str,
                tool: &'static str,
                args: Value,
            ) -> mpsc::Receiver<Value> {
                let (sent, received) = mpsc::channel();
                let (h, runtime) = (Arc::clone(&self.h), self.rt.handle().clone());
                scope.spawn(move || {
                    let _ctx = runtime.enter();
                    let _ = sent.send(call_as(&h, session, tool, &args));
                });
                received
            }

            /// `tool`'s reply, run on its own thread while another agent's adapter call is held
            /// at the gate (or holds the compiler pool). A call that waited for the held one
            /// could not answer before the gate opens, which the test only does afterwards, so
            /// it trips the [`UNBLOCKED`] hang guard instead of racing a wall-clock budget.
            fn unblocked(&self, session: &'static str, tool: &'static str, args: &Value) -> Value {
                std::thread::scope(|scope| {
                    let reply = self.spawn_call(scope, session, tool, args.clone());
                    reply.recv_timeout(UNBLOCKED).unwrap_or_else(|_| {
                        // Let the stuck call (and this scope's join) finish, then fail.
                        self.gate.release();
                        panic!("{tool} waited for another agent's held adapter call");
                    })
                })
            }
        }

        fn rpc_error_code(reply: &Value) -> Option<i64> {
            reply.pointer("/error/code").and_then(Value::as_i64)
        }

        #[test]
        fn another_agents_slow_staging_never_blocks_begin_abort_or_reads() {
            let g = Gated::open("stage-unblocked", CompilerPoolConfig::default());
            let _ctx = g.rt.enter();
            let tx_a = g.begin("agent-a");
            let tx_b = g.begin("agent-b");
            std::thread::scope(|scope| {
                let staged = g.spawn_call(
                    scope,
                    "agent-a",
                    "write_symbol",
                    json!({ "tx_id": tx_a, "symbol_id": "alpha", "body": "fn alpha() { 1 }" }),
                );
                // Agent A is now inside the (slow) adapter, on the fast AST staging lane (issue
                // #100: never a compiler-pool worker).
                let (instance, method) = g.next_entered();
                assert_eq!(instance, "fast", "{instance} ran {method}");

                // Agent B: begin_tx, tx-scoped read, tx-free read, staging its OWN tx's
                // bookkeeping and abort all answer at once.
                let begun = g.unblocked("agent-b", "begin_tx", &json!({}));
                let tx_c = ok_response("begin_tx", &begun)["result"]["tx_id"]
                    .as_u64()
                    .unwrap();
                let read = g.unblocked(
                    "agent-b",
                    "read_symbol",
                    &json!({ "symbol_id": "alpha", "tx_id": tx_b }),
                );
                let read = ok_response("read_symbol", &read);
                assert_eq!(read["result"]["symbol"]["body"], json!("fn alpha() {}"));
                let read = g.unblocked("agent-b", "read_symbol", &json!({ "symbol_id": "beta" }));
                ok_response("read_symbol", &read);
                for tool in registered_tools(ToolDescriptor::tx_detached_read) {
                    if tool == "read_dependency" {
                        continue;
                    }
                    let args = json!({ "tx_id": tx_b, "symbol_id": "alpha", "symbol_ids": ["alpha"], "query": "alp",
                        "pattern": "alpha", "target": "main" });
                    // A lock wait would last until the gate opens.
                    g.unblocked("agent-b", tool, &args);
                }
                let aborted = g.unblocked("agent-b", "abort", &json!({ "tx_id": tx_c }));
                ok_response("abort", &aborted);
                // ... all while A's call is still blocked in the adapter.
                assert!(
                    staged.try_recv().is_err(),
                    "A finished before the gate opened"
                );

                g.gate.release();
                let reply = staged.recv_timeout(PATIENCE).unwrap();
                ok_response("write_symbol", &reply);
            });
            // A's write landed on its tx; B's tx never saw it; `main` is untouched.
            let mine = ok_response(
                "read_symbol",
                &call_as(
                    &g.h,
                    "agent-a",
                    "read_symbol",
                    &json!({ "symbol_id": "alpha", "tx_id": tx_a }),
                ),
            );
            assert_eq!(mine["result"]["symbol"]["body"], json!("fn alpha() { 1 }"));
            let theirs = ok_response(
                "read_symbol",
                &call_as(
                    &g.h,
                    "agent-b",
                    "read_symbol",
                    &json!({ "symbol_id": "alpha", "tx_id": tx_b }),
                ),
            );
            assert_eq!(theirs["result"]["symbol"]["body"], json!("fn alpha() {}"));
            assert_eq!(g.h.mcp().open_tx_count(), 2);
        }

        /// #281: a slow `plan_move_containers` (a dry run over a 44-crate workspace) ran under
        /// the runtime lock and stalled every other agent's `head` / `begin_tx` / reads for its
        /// whole duration. It now runs on a detached tx copy, off the lock.
        #[test]
        fn a_slow_plan_move_containers_never_blocks_head_begin_or_reads() {
            let g = Gated::open("plan-move-unblocked", CompilerPoolConfig::default());
            let _ctx = g.rt.enter();
            let tx_a = g.begin("agent-a");
            let tx_b = g.begin("agent-b");
            std::thread::scope(|scope| {
                let planned = g.spawn_call(
                    scope,
                    "agent-a",
                    "plan_move_containers",
                    json!({ "tx_id": tx_a, "moves": [{ "from_path": "src/a.test", "to_path": "src/moved/a.test" }] }),
                );
                let (_, method) = g.next_entered();
                assert_eq!(method, "plan_move_containers");

                ok_response("head", &g.unblocked("agent-b", "head", &json!({})));
                let begun = g.unblocked("agent-b", "begin_tx", &json!({}));
                let tx_c = ok_response("begin_tx", &begun)["result"]["tx_id"]
                    .as_u64()
                    .unwrap();
                let read = g.unblocked(
                    "agent-b",
                    "read_container",
                    &json!({ "container_id": "ctr_a" }),
                );
                ok_response("read_container", &read);
                let read = g.unblocked(
                    "agent-b",
                    "read_symbol",
                    &json!({ "symbol_id": "alpha", "tx_id": tx_b }),
                );
                ok_response("read_symbol", &read);
                ok_response(
                    "abort",
                    &g.unblocked("agent-b", "abort", &json!({ "tx_id": tx_c })),
                );
                assert!(
                    planned.try_recv().is_err(),
                    "the plan finished before the gate opened"
                );

                g.gate.release();
                let reply = planned.recv_timeout(PATIENCE).unwrap();
                let plan = ok_response("plan_move_containers", &reply);
                assert_eq!(plan["result"]["dry_run"], json!(true));
            });
            // The dry run staged nothing and left both txs open.
            assert_eq!(g.h.mcp().open_tx_count(), 2);
        }

        #[test]
        fn a_second_mutation_or_commit_on_a_staging_tx_is_busy_and_no_write_is_lost() {
            let g = Gated::open("stage-busy", CompilerPoolConfig::default());
            let _ctx = g.rt.enter();
            let tx = g.begin("agent-a");
            std::thread::scope(|scope| {
                let staged = g.spawn_call(
                    scope,
                    "agent-a",
                    "write_symbol",
                    json!({ "tx_id": tx, "symbol_id": "alpha", "body": "fn alpha() { 1 }" }),
                );
                g.next_entered();
                for (tool, args) in [
                    ("commit", json!({ "tx_id": tx, "message": "racing" })),
                    (
                        "write_symbol",
                        json!({ "tx_id": tx, "symbol_id": "beta", "body": "fn beta() { 2 }" }),
                    ),
                    (
                        "replace_in_symbol",
                        json!({ "tx_id": tx, "symbol_id": "alpha", "old": "{}", "new": "{ 3 }" }),
                    ),
                    (
                        "delete_symbol",
                        json!({ "tx_id": tx, "symbol_id": "gamma" }),
                    ),
                    (
                        "stage_batch",
                        json!({ "tx_id": tx, "ops": [{ "op": "delete_symbol", "symbol_id": "gamma" }] }),
                    ),
                    ("rebase_tx", json!({ "tx_id": tx })),
                ] {
                    let reply = g.unblocked("agent-a", tool, &args);
                    assert_eq!(
                        rpc_error_code(&reply),
                        Some(rpc_code::TX_BUSY),
                        "{tool}: {reply}"
                    );
                }
                // Reads of the same tx still answer (from the tx as it was before the stage).
                let read = g.unblocked(
                    "agent-a",
                    "read_symbol",
                    &json!({ "symbol_id": "alpha", "tx_id": tx }),
                );
                let read = ok_response("read_symbol", &read);
                assert_eq!(read["result"]["symbol"]["body"], json!("fn alpha() {}"));
                g.gate.release();
                ok_response("write_symbol", &staged.recv_timeout(PATIENCE).unwrap());
            });
            // The in-flight write landed, the refused ones staged nothing, and it commits.
            let read = ok_response(
                "read_symbol",
                &call_as(
                    &g.h,
                    "agent-a",
                    "read_symbol",
                    &json!({ "symbol_id": "gamma", "tx_id": tx }),
                ),
            );
            assert_eq!(
                read["result"]["symbol"]["body"],
                json!("fn gamma() { alpha() }")
            );
            let diff = ok_response(
                "diff_tx",
                &call_as(&g.h, "agent-a", "diff_tx", &json!({ "tx_id": tx })),
            );
            assert_eq!(
                diff["result"]["summary"]["symbols_modified"],
                json!(1),
                "{diff}"
            );
            ok_response(
                "commit",
                &call_as(
                    &g.h,
                    "agent-a",
                    "commit",
                    &json!({ "tx_id": tx, "message": "landed" }),
                ),
            );
            let main = ok_response(
                "read_symbol",
                &call_as(
                    &g.h,
                    "agent-a",
                    "read_symbol",
                    &json!({ "symbol_id": "alpha" }),
                ),
            );
            assert_eq!(main["result"]["symbol"]["body"], json!("fn alpha() { 1 }"));
            assert_eq!(g.h.mcp().open_tx_count(), 0);
        }

        #[test]
        fn abort_during_an_off_lock_stage_lands_nothing_and_reports_tx_not_found() {
            let g = Gated::open("stage-abort", CompilerPoolConfig::default());
            let _ctx = g.rt.enter();
            let tx = g.begin("agent-a");
            std::thread::scope(|scope| {
                let staged = g.spawn_call(
                    scope,
                    "agent-a",
                    "write_symbol",
                    json!({ "tx_id": tx, "symbol_id": "alpha", "body": "fn alpha() { 1 }" }),
                );
                g.next_entered();
                let aborted = g.unblocked("agent-a", "abort", &json!({ "tx_id": tx }));
                ok_response("abort", &aborted);
                assert_eq!(g.h.mcp().open_tx_count(), 0);
                g.gate.release();
                let reply = staged.recv_timeout(PATIENCE).unwrap();
                let resp = tool_response(&reply).unwrap();
                assert_eq!(resp["ok"], json!(false), "{resp}");
                assert_eq!(
                    resp["result"]["error"],
                    json!(format!("tx not found: {tx}"))
                );
            });
            assert_eq!(g.h.mcp().open_tx_count(), 0);
            // Nothing leaked: `main` is untouched and a fresh tx stages and reads normally.
            let main = ok_response(
                "read_symbol",
                &call_as(
                    &g.h,
                    "agent-a",
                    "read_symbol",
                    &json!({ "symbol_id": "alpha" }),
                ),
            );
            assert_eq!(main["result"]["symbol"]["body"], json!("fn alpha() {}"));
            let next = g.begin("agent-a");
            ok_response(
                "write_symbol",
                &call_as(
                    &g.h,
                    "agent-a",
                    "write_symbol",
                    &json!({ "tx_id": next, "symbol_id": "alpha", "body": "fn alpha() { 2 }" }),
                ),
            );
        }

        #[test]
        fn write_file_validation_tracks_a_worker_and_budget_until_it_exits_after_abort() {
            use crate::scheduler::COMPILE_WEIGHT_MB;

            let g = Gated::open("validation-accounting", CompilerPoolConfig::default());
            g.gate.validation_only.store(true, Ordering::Relaxed);
            let _ctx = g.rt.enter();
            let tx = g.begin("agent-a");
            let pool = g.h.compiler_pool();
            let scheduler = g.h.mcp().scheduler();
            std::thread::scope(|scope| {
                let staged = g.spawn_call(scope, "agent-a", "write_file", json!({
                    "tx_id": tx, "path": "src/metrics.test", "content": "fn metrics() {}", "validate": true
                }));
                let entered = g.next_entered();
                let in_flight = (
                    pool.active_workers(),
                    pool.idle_workers(),
                    scheduler.snapshot().used_mb,
                );
                let aborted = call_as(&g.h, "agent-a", "abort", &json!({"tx_id": tx}));
                let after_abort = (pool.active_workers(), scheduler.snapshot().used_mb);
                g.gate.release();
                assert_eq!(entered, ("fast".to_owned(), "validate_scoped"));
                assert_eq!(in_flight, (1, pool.max_workers(), COMPILE_WEIGHT_MB));
                ok_response("abort", &aborted);
                assert_eq!(after_abort, (1, COMPILE_WEIGHT_MB));
                let reply = staged.recv_timeout(PATIENCE).unwrap();
                assert_eq!(tool_response(&reply).unwrap()["ok"], false, "{reply}");
            });
            assert_eq!(pool.active_workers(), 0);
            assert!(scheduler.snapshot().is_drained());
        }

        #[test]
        fn slow_preview_tx_runs_on_a_pool_worker_and_never_blocks_other_agents() {
            let g = Gated::open("preview", CompilerPoolConfig::default());
            let _ctx = g.rt.enter();
            let tx_a = g.begin("agent-a");
            // Stage with the gate open, then close it for the preview's validation.
            g.gate.release();
            ok_response(
                "delete_symbol",
                &call_as(
                    &g.h,
                    "agent-a",
                    "delete_symbol",
                    &json!({ "tx_id": tx_a, "symbol_id": "gamma" }),
                ),
            );
            while g.entered.try_recv().is_ok() {}
            g.gate.close();
            std::thread::scope(|scope| {
                let preview =
                    g.spawn_call(scope, "agent-a", "preview_tx", json!({ "tx_id": tx_a }));
                let (instance, method) = g.next_entered();
                assert!(instance.starts_with("worker-"), "{instance} ran {method}");
                let begun = g.unblocked("agent-b", "begin_tx", &json!({}));
                let tx_b = ok_response("begin_tx", &begun)["result"]["tx_id"]
                    .as_u64()
                    .unwrap();
                let read = g.unblocked(
                    "agent-b",
                    "read_symbol",
                    &json!({ "symbol_id": "alpha", "tx_id": tx_b }),
                );
                ok_response("read_symbol", &read);
                let aborted = g.unblocked("agent-b", "abort", &json!({ "tx_id": tx_b }));
                ok_response("abort", &aborted);
                assert!(preview.try_recv().is_err());
                g.gate.release();
                let report = ok_response("preview_tx", &preview.recv_timeout(PATIENCE).unwrap());
                assert_eq!(report["result"]["would_commit"], json!(true), "{report}");
            });
        }

        #[test]
        fn exhausting_commit_retries_does_not_block_an_unrelated_commit() {
            let (sent, events) = mpsc::channel();
            let g = Gated::open_with_adapter(
                "commit-unblocked",
                CompilerPoolConfig {
                    max_workers: 2,
                    ..CompilerPoolConfig::default()
                },
                Some(&sent),
            );
            let _ctx = g.rt.enter();
            ok_response(
                "create_branch",
                &call_as(
                    &g.h,
                    "agent-a",
                    "create_branch",
                    &json!({ "name": "side", "from_ref": "main" }),
                ),
            );
            let slow = g.begin("agent-a");
            let other_ref = g.begin_on("agent-c", "side");
            g.write(
                "agent-a",
                slow,
                "beta",
                "fn beta() { alpha(); /* hold validation */ }",
            );
            g.write(
                "agent-c",
                other_ref,
                "gamma",
                "fn gamma() { alpha(); /* side */ }",
            );

            std::thread::scope(|scope| {
                let (h, runtime) = (Arc::clone(&g.h), g.rt.handle().clone());
                scope.spawn(move || {
                    let _ctx = runtime.enter();
                    let reply = call_as(&h, "agent-a", "commit", &json!({ "tx_id": slow }));
                    let _ = sent.send(CommitValidation::Finished(reply));
                });

                // Move the dependency every time the slow commit validates, through the
                // initial attempt and all optimistic retries. Each edit lands through MCP.
                for attempt in 0..=MCP_MAX_RETRIES {
                    let CommitValidation::Paused(resume) = events.recv_timeout(PATIENCE).unwrap()
                    else {
                        panic!("commit stopped before validation attempt {attempt}");
                    };
                    let edit = g.begin("agent-b");
                    g.write(
                        "agent-b",
                        edit,
                        "alpha",
                        &format!("fn alpha() {{ {attempt} }}"),
                    );
                    ok_response(
                        "commit",
                        &call_as(&g.h, "agent-b", "commit", &json!({ "tx_id": edit })),
                    );
                    drop(resume);
                }

                // After retry exhaustion the caller may be asked to rebase. If it continues
                // validating, it must leave the unrelated ref free to commit meanwhile.
                let (resume, finished) = match events.recv_timeout(PATIENCE).unwrap() {
                    CommitValidation::Paused(resume) => (Some(resume), None),
                    CommitValidation::Finished(reply) => (None, Some(reply)),
                };
                let other = g.spawn_call(scope, "agent-c", "commit", json!({ "tx_id": other_ref }));
                let result = other.recv_timeout(Duration::from_secs(5));
                drop(resume);
                ok_response(
                    "commit",
                    &result.expect("unrelated ref blocked behind exhausted commit retries"),
                );

                let finished = finished.unwrap_or_else(|| {
                    let CommitValidation::Finished(reply) = events.recv_timeout(PATIENCE).unwrap()
                    else {
                        panic!("the slow commit kept retrying after the final attempt");
                    };
                    reply
                });
                let response = tool_response(&finished).unwrap();
                if response["ok"] == json!(false) {
                    assert_eq!(
                        response["result"]["needs_rebase"],
                        json!(true),
                        "{response}"
                    );
                    assert_eq!(response["result"]["tx_alive"], json!(true), "{response}");
                }
            });
        }

        #[test]
        fn a_saturated_pool_refuses_preview_but_the_fast_lane_still_stages() {
            let g = Gated::open(
                "overloaded",
                CompilerPoolConfig {
                    max_workers: 1,
                    max_queue_depth: 0,
                    retry_after_secs: 3,
                },
            );
            g.gate.release();
            let _ctx = g.rt.enter();
            let tx = g.begin("agent-a");
            let held = g.rt.block_on(g.h.compiler_pool().acquire()).unwrap();
            // Issue #100: staging never takes a compiler worker (fast AST lane), so it lands
            // at once while the pool is saturated; only the compiler-bound preview is refused.
            let staged = g.unblocked(
                "agent-a",
                "write_symbol",
                &json!({ "tx_id": tx, "symbol_id": "beta", "body": "fn beta() { 2 }" }),
            );
            ok_response("write_symbol", &staged);
            {
                let (tool, args) = ("preview_tx", json!({ "tx_id": tx }));
                let reply = call_as(&g.h, "agent-a", tool, &args);
                assert_eq!(
                    rpc_error_code(&reply),
                    Some(rpc_code::OVERLOADED),
                    "{tool}: {reply}"
                );
                assert_eq!(
                    reply["error"]["data"]["retry_after_secs"],
                    json!(3),
                    "{reply}"
                );
                assert_eq!(reply["error"]["data"]["tx_alive"], json!(true), "{reply}");
            }
            assert_eq!(g.h.mcp().open_tx_count(), 1);
            drop(held);
            // The refused stage left no busy mark behind: the retry stages.
            ok_response(
                "write_symbol",
                &call_as(
                    &g.h,
                    "agent-a",
                    "write_symbol",
                    &json!({ "tx_id": tx, "symbol_id": "alpha", "body": "fn alpha() { 1 }" }),
                ),
            );
        }

        /// Every routed staging tool runs on the detached path without a store write being
        /// refused (`PooledReads`) and leaves its effect on the stateful tx.
        #[test]
        fn every_detached_staging_tool_only_reads_the_store() {
            let g = Gated::open("stage-tools", CompilerPoolConfig::default());
            g.gate.release();
            let _ctx = g.rt.enter();
            let tx = g.begin("agent-a");
            let calls = [
                (
                    "write_symbol",
                    json!({ "symbol_id": "alpha", "body": "fn alpha() { 1 }" }),
                ),
                (
                    "replace_in_symbol",
                    json!({ "symbol_id": "alpha", "old": "1", "new": "2" }),
                ),
                (
                    "rename_symbol",
                    json!({ "symbol_id": "beta", "new_name": "beta2", "update_references": false }),
                ),
                (
                    "rename_symbol",
                    json!({ "symbol_id": "gamma", "new_name": "gamma2" }),
                ),
                (
                    "move_symbol",
                    json!({ "symbol_id": "beta", "container_id": "ctr_b" }),
                ),
                ("delete_symbol", json!({ "symbol_id": "gamma" })),
                (
                    "create_container",
                    json!({ "path": "src/new_mod.test", "language": "test" }),
                ),
                (
                    "create_symbol",
                    json!({ "path": "src/new_mod.test", "body": "fn fresh() {}", "name": "fresh",
                        "kind": "function", "namespace": "value", "contract_surface": "fn fresh()" }),
                ),
                (
                    "update_container_imports",
                    json!({ "path": "src/new_mod.test", "external_imports": ["use x;"] }),
                ),
                (
                    "stage_batch",
                    json!({ "ops": [{ "op": "write_symbol", "symbol_id": "alpha", "body": "fn alpha() { 4 }" }] }),
                ),
                (
                    "write_file",
                    json!({ "path": "src/whole.test", "content": "fn whole() {}" }),
                ),
                ("delete_container", json!({ "path": "src/new_mod.test" })),
                ("move_containers", json!({ "moves": [] })),
            ];
            let mut seen = BTreeSet::new();
            for (tool, mut args) in calls {
                assert!(ToolDescriptor::of(tool).tx_detached_stage(), "{tool}");
                seen.insert(tool);
                args["tx_id"] = json!(tx);
                let reply = call_as(&g.h, "agent-a", tool, &args);
                let text = reply.to_string();
                assert!(
                    !text.contains("pooled read path is read-only"),
                    "{tool}: {reply}"
                );
                assert!(!text.contains("tx not found"), "{tool}: {reply}");
                if tool == "write_file" {
                    ok_response(tool, &reply);
                }
            }
            assert_eq!(
                seen.len(),
                // `run_codegen` needs a configured generator: covered by its own test.
                registered_tools(ToolDescriptor::tx_detached_stage).len() - 1,
                "every staging tool is exercised"
            );
            let read = ok_response(
                "read_symbol",
                &call_as(
                    &g.h,
                    "agent-a",
                    "read_symbol",
                    &json!({ "symbol_id": "alpha", "tx_id": tx }),
                ),
            );
            assert_eq!(read["result"]["symbol"]["body"], json!("fn alpha() { 4 }"));
            let whole = ok_response(
                "read_symbol",
                &call_as(
                    &g.h,
                    "agent-a",
                    "read_symbol",
                    &json!({ "symbol_id": "sym_src_whole_test", "tx_id": tx }),
                ),
            );
            assert_eq!(whole["result"]["symbol"]["body"], json!("fn whole() {}"));
        }

        #[test]
        fn readers_share_one_dep_cache_and_idle_readers_stay_bounded() {
            let g = Gated::open("reader-bound", CompilerPoolConfig::default());
            g.gate.release();
            let tx = g.begin("agent-a");
            let (h, rt) = (&g.h, g.rt.handle());
            std::thread::scope(|scope| {
                for i in 0..4 * MCP_MAX_IDLE_READERS {
                    scope.spawn(move || {
                        let _ctx = rt.enter();
                        let args = if i % 2 == 0 {
                            json!({ "symbol_id": "alpha" })
                        } else {
                            json!({ "symbol_id": "alpha", "tx_id": tx })
                        };
                        ok_response(
                            "read_symbol",
                            &call_as(h, &format!("s{i}"), "read_symbol", &args),
                        );
                    });
                }
            });
            let idle = g.h.mcp().idle_readers();
            assert!(
                (1..=MCP_MAX_IDLE_READERS).contains(&idle),
                "{idle} idle readers"
            );
            assert!(g.h.mcp().readers_share_dep_cache());
        }
    }
}

/// Issue #184 through the hosted path: pooled (detached) reads track containers in the shared
/// session cursor, teammates' public additions ride the next reply once, and the session's own
/// two-phase commits are never reported back to it.
#[cfg(test)]
mod sibling_additions_tests {
    use crate::mcp_http::{McpBackend, tool_response};
    use crate::registry::{RegistryConfig, RepoHandle, RepoRegistry};
    use sace_engine::{Clock, SimClock};
    use serde_json::{Value, json};
    use std::path::PathBuf;
    use std::sync::Arc;

    fn scratch(name: &str) -> PathBuf {
        let dir = std::env::temp_dir()
            .join("sace-sibling-additions-tests")
            .join(format!("{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        dir
    }

    /// Repo `r`: `settings.toml` (`[alpha]`, `[beta]`) and `other.toml` (`[gamma]`).
    fn seeded(name: &str) -> (RepoRegistry, Arc<RepoHandle>, PathBuf) {
        let root = scratch(&format!("{name}-repo"));
        std::fs::write(
            root.join("settings.toml"),
            "[alpha]\nx = 1\n\n[beta]\ny = 2\n",
        )
        .unwrap();
        std::fs::write(root.join("other.toml"), "[gamma]\nz = 3\n").unwrap();
        let data = scratch(&format!("{name}-data"));
        let clock: Arc<dyn Clock> = Arc::new(SimClock::new(1_700_000_000_000));
        let reg = RepoRegistry::open(RegistryConfig::new(&data), clock).unwrap();
        let builtins = vec![("config".to_string(), vec!["builtin".to_string()])];
        reg.import_repo_with_adapters("r", &root, "seed", builtins)
            .unwrap();
        let handle = reg.open_or_get("r").unwrap();
        (reg, handle, root)
    }

    /// The `ToolResponse` of one successful `tools/call` by `session`.
    fn call(handle: &RepoHandle, session: &str, tool: &str, args: &Value) -> Value {
        let msg = json!({
            "jsonrpc": "2.0", "id": 1, "method": "tools/call",
            "params": { "name": tool, "arguments": args },
        });
        let reply = handle.handle_jsonrpc(session, &msg).unwrap();
        let resp = tool_response(&reply).unwrap_or_else(|| panic!("{tool}: {reply}"));
        assert_eq!(resp["ok"], json!(true), "{tool}: {resp}");
        resp
    }

    /// `call` from a blocking thread inside the Tokio runtime, as `sace-server` runs MCP calls,
    /// so `commit` takes the two-phase `RepoCommitter` path.
    async fn call_pooled(
        handle: &Arc<RepoHandle>,
        session: &'static str,
        tool: &'static str,
        args: Value,
    ) -> Value {
        let handle = Arc::clone(handle);
        tokio::task::spawn_blocking(move || call(&handle, session, tool, &args))
            .await
            .unwrap()
    }

    /// `session` lands one new `[name]` table in `path` (begin, create, two-phase commit) and
    /// returns the commit's `ToolResponse`.
    async fn land(
        handle: &Arc<RepoHandle>,
        session: &'static str,
        path: &'static str,
        name: &'static str,
    ) -> Value {
        let begun = call_pooled(handle, session, "begin_tx", json!({ "agent_id": session })).await;
        let tx = begun["result"]["tx_id"].as_u64().unwrap();
        let create = json!({
            "tx_id": tx, "path": path, "display_name": format!("[{name}]"),
            "body": format!("[{name}]\nv = 1\n"),
        });
        call_pooled(handle, session, "create_symbol", create).await;
        let committed = call_pooled(handle, session, "commit", json!({ "tx_id": tx })).await;
        assert!(
            committed["result"]["two_phase"].is_object(),
            "the commit must take the two-phase path: {committed}"
        );
        committed
    }

    fn sibling_names(resp: &Value) -> Vec<String> {
        resp["warnings"]["sibling_additions"]
            .as_array()
            .map(|items| {
                items
                    .iter()
                    .map(|item| item["name"].as_str().unwrap().to_string())
                    .collect()
            })
            .unwrap_or_default()
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn pooled_reads_track_containers_and_own_two_phase_commits_stay_silent() {
        let (_reg, handle, root) = seeded("hosted");
        let found = call_pooled(&handle, "me", "search_symbols", json!({ "query": "alpha" })).await;
        let alpha = found["result"]["matches"][0]["symbol_id"]
            .as_str()
            .unwrap()
            .to_string();
        // A pooled (detached) read of `[alpha]` tracks `settings.toml` for session `me`.
        let read = call_pooled(&handle, "me", "read_symbol", json!({ "symbol_id": alpha })).await;
        assert!(sibling_names(&read).is_empty(), "{read}");

        // A teammate adds a public table there and another in the unread `other.toml`.
        land(&handle, "mate", "settings.toml", "delta").await;
        land(&handle, "mate", "other.toml", "far").await;
        let told = call_pooled(&handle, "me", "head", json!({})).await;
        let names = sibling_names(&told);
        assert_eq!(names.len(), 1, "{told}");
        assert!(names[0].contains("delta"), "{told}");
        assert!(told["warnings"]["note"].is_string(), "{told}");
        let quiet = call_pooled(&handle, "me", "head", json!({})).await;
        assert!(quiet.get("warnings").is_none(), "delivered once: {quiet}");

        // `me` lands its own table in the container it read: not reported, on the commit
        // reply (the two-phase path) or after it.
        let own = land(&handle, "me", "settings.toml", "epsilon").await;
        assert!(sibling_names(&own).is_empty(), "{own}");
        let after = call_pooled(&handle, "me", "head", json!({})).await;
        assert!(sibling_names(&after).is_empty(), "{after}");

        drop(handle);
        let _ = std::fs::remove_dir_all(root);
    }
}

#[cfg(test)]
mod test_slot_tests {
    use super::{TestSlotPool, is_cargo_run, slot_target_dir};
    use crate::mcp_http::{McpBackend, tool_response};
    use crate::registry::{RegistryConfig, RepoHandle, RepoRegistry};
    use sace_engine::{Clock, SimClock};
    use sace_model::Snapshot;
    use serde_json::{Value, json};
    use std::path::{Path, PathBuf};
    use std::sync::{Arc, mpsc};
    use std::time::Duration;

    /// Upper bound of every wait below: only ever reached when the code under test is broken.
    const PATIENCE: Duration = Duration::from_secs(90);

    fn slot_test_dir(name: &str) -> PathBuf {
        let dir = std::env::temp_dir()
            .join("sace-test-slot-tests")
            .join(format!("{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        dir
    }

    /// A registry with one imported (empty) repo allowing `slots` concurrent Cargo runs.
    fn slotted_repo(name: &str, slots: usize) -> (RepoRegistry, Arc<RepoHandle>, PathBuf) {
        let dir = slot_test_dir(name);
        let mut config = RegistryConfig::new(dir.join("data"));
        config.test_slots_per_repo = slots;
        let clock: Arc<dyn Clock> = Arc::new(SimClock::new(1_700_000_000_000));
        let reg = RepoRegistry::open(config, clock).unwrap();
        reg.import_snapshot(
            reg.new_entry(name, None, Vec::new()).unwrap(),
            "seed",
            Snapshot::default(),
        )
        .unwrap();
        let handle = reg.open_or_get(name).unwrap();
        (reg, handle, dir)
    }

    /// `run_tests { command: "sh", args: ["-c", script] }` on a background thread; the receiver
    /// yields its `ToolResponse` JSON.
    fn spawn_run(handle: &Arc<RepoHandle>, session: &str, script: String) -> mpsc::Receiver<Value> {
        let (tx, rx) = mpsc::channel();
        let handle = Arc::clone(handle);
        let session = session.to_string();
        std::thread::spawn(move || {
            let args = json!({
                "command": "sh", "args": ["-c", script], "timeout_ms": 120_000,
            });
            let _ = tx.send(run_tests(&handle, &session, &args));
        });
        rx
    }

    /// Block (bounded by `PATIENCE`) until `path` exists.
    fn wait_for(path: &Path) {
        for _ in 0..PATIENCE.as_millis() / 20 {
            if path.exists() {
                return;
            }
            std::thread::sleep(Duration::from_millis(20));
        }
        panic!("{} never appeared", path.display());
    }

    /// Record the target dir, then hold the slot until the test writes a release marker.
    /// The `command -v cargo` probe selects the Cargo pool without starting a build.
    fn held_script(dir: &Path, tag: &str, cargo: bool) -> String {
        let d = dir.display();
        let prefix = if cargo {
            "command -v cargo >/dev/null; "
        } else {
            ""
        };
        format!(
            "{prefix}echo \"$CARGO_TARGET_DIR\" > '{d}/started-{tag}'; i=0; \
             while [ ! -f '{d}/release' ]; do i=$((i+1)); [ $i -gt 1200 ] && exit 3; \
             sleep 0.05; done; echo done-{tag}"
        )
    }

    fn started_dir(dir: &Path, tag: &str) -> PathBuf {
        PathBuf::from(
            std::fs::read_to_string(dir.join(format!("started-{tag}")))
                .unwrap()
                .trim(),
        )
    }

    fn assert_passed(report: &Value) {
        assert_eq!(report["ok"], json!(true), "{report}");
        assert_eq!(report["result"]["passed"], json!(true), "{report}");
    }

    #[test]
    fn pool_hands_out_the_lowest_free_slot_and_takes_it_back_on_drop() {
        let pool = TestSlotPool::new(3);
        assert_eq!((pool.capacity(), pool.available()), (3, 3));
        let a = pool.acquire();
        let b = pool.acquire();
        assert_eq!((a.index(), b.index()), (0, 1));
        drop(a);
        assert_eq!(pool.available(), 2);
        let c = pool.acquire();
        assert_eq!(c.index(), 0, "the lowest free index first");
        drop((b, c));
        assert_eq!(pool.available(), 3);
        assert_eq!(TestSlotPool::new(0).capacity(), 1, "never below one slot");
    }

    #[test]
    fn a_full_pool_blocks_the_next_acquirer_until_a_slot_drops() {
        let pool = Arc::new(TestSlotPool::new(2));
        let held = [pool.acquire(), pool.acquire()];
        let (tx, rx) = mpsc::channel();
        let waiter = {
            let pool = Arc::clone(&pool);
            std::thread::spawn(move || {
                let slot = pool.acquire();
                tx.send(slot.index()).unwrap();
            })
        };
        assert!(
            rx.recv_timeout(Duration::from_millis(200)).is_err(),
            "acquired a slot of a full pool"
        );
        let [first, second] = held;
        drop(second);
        assert_eq!(rx.recv_timeout(PATIENCE).unwrap(), 1, "woken by the drop");
        waiter.join().unwrap();
        drop(first);
        assert_eq!(pool.available(), 2);
    }

    #[test]
    fn pools_own_their_warm_state_and_signal_every_release() {
        let signal = Arc::new(crate::scheduler::CapacitySignal::default());
        let pool = TestSlotPool::new(1).with_release_signal(Arc::clone(&signal));
        let other = TestSlotPool::new(1);
        assert_ne!(
            pool.workspace_id(),
            other.workspace_id(),
            "no shared workspaces"
        );
        let seen = signal.generation();
        let slot = pool.acquire();
        assert_eq!(signal.generation(), seen, "acquiring is silent");
        drop(slot);
        assert_ne!(
            signal.generation(),
            seen,
            "a returned slot wakes queued tests"
        );
        // Dropping a pool drops its warm manifests with it: nothing is keyed by its address.
        drop(pool);
        drop(other);
    }

    #[test]
    fn a_panicking_holder_still_returns_its_slot() {
        let pool = Arc::new(TestSlotPool::new(1));
        let holder = {
            let pool = Arc::clone(&pool);
            std::thread::spawn(move || {
                let _slot = pool.acquire();
                panic!("holder panics while holding slot 0");
            })
        };
        assert!(holder.join().is_err());
        assert_eq!(pool.available(), 1);
        assert_eq!(pool.acquire().index(), 0);
    }

    #[test]
    fn cargo_detection_only_counts_command_positions() {
        let run = |command: &str, args: &[&str]| json!({ "command": command, "args": args });
        for cargo in [
            run("sh", &["-c", "command -v cargo >/dev/null; echo ok"]),
            run("xargs", &["-n1", "cargo"]),
            run("timeout", &["60", "cargo", "test"]),
            run(
                "sh",
                &["-c", "if true; then RUSTFLAGS='-D warnings' cargo test; fi"],
            ),
            run("cmd.exe", &["/D", "/C", "cargo --version & echo done"]),
        ] {
            assert!(is_cargo_run(&cargo), "{cargo}");
        }
        for other in [
            run("echo", &["cargo"]),
            run("sh", &["-c", "echo cargo; printf 'cargo test'"]),
            run("sh", &["-c", ": cargo"]),
            run("grep", &["-r", "cargo", "."]),
            run("python3", &["-m", "pytest", "-k", "cargo"]),
        ] {
            assert!(!is_cargo_run(&other), "{other}");
        }
    }

    #[test]
    fn cargo_runs_are_recognized_by_program_name_and_shell_words() {
        let run = |command: &str, args: &[&str]| json!({ "command": command, "args": args });
        for cargo in [
            run("cargo", &["test", "-p", "x"]),
            run("/home/u/.cargo/bin/cargo", &["clippy"]),
            run("cargo.exe", &["test"]),
            run("cargo-nextest", &["run"]),
            run("rustc", &["--test", "lib.rs"]),
            run("rustup", &["run", "nightly", "cargo", "test"]),
            run("sh", &["-c", "cargo test"]),
            run("bash", &["-lc", "set -e; cd crates/x && cargo fmt --check"]),
            run("/bin/sh", &["-c", "(cargo build)|tail"]),
            run("env", &["RUSTFLAGS=-Dwarnings", "cargo", "test"]),
            run("sh", &["-c", "X=$(cargo metadata)"]),
            json!({ "commands": [["pytest"], ["cargo", "test"]] }),
        ] {
            assert!(is_cargo_run(&cargo), "{cargo}");
        }
        for other in [
            run("vitest", &["run"]),
            run("npm", &["test"]),
            run("pnpm", &["exec", "vitest"]),
            run("node", &["--test"]),
            run("pytest", &["-q", "tests/test_cargo_parse.py"]),
            run("phpunit", &[]),
            run("go", &["test", "./..."]),
            run("swift", &["test"]),
            run("gradle", &["test"]),
            run("/bin/sh", &["-c", "echo ok"]),
            run("make", &["test"]),
            json!({ "command": "true" }),
            json!({}),
        ] {
            assert!(!is_cargo_run(&other), "{other}");
        }
    }

    /// Use MCP dispatch so explicit commands and named suites both exercise slot selection.
    fn run_tests(handle: &RepoHandle, session: &str, args: &Value) -> Value {
        let message = json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "tools/call",
            "params": { "name": "run_tests", "arguments": args },
        });
        tool_response(&handle.handle_jsonrpc(session, &message).unwrap()).unwrap()
    }

    fn warm_workspace(report: &Value) -> PathBuf {
        assert_passed(report);
        assert!(report["result"]["workspace_sync"].is_object(), "{report}");
        let workspace = PathBuf::from(report["result"]["workspace"].as_str().unwrap());
        assert!(workspace.is_dir(), "workspace removed after run: {report}");
        workspace
    }

    #[test]
    fn bare_commands_and_resolved_suites_reuse_warm_workspaces() {
        let dir = slot_test_dir("named-warm-workspaces");
        let root = dir.join("checkout");
        std::fs::create_dir_all(&root).unwrap();

        #[cfg(not(windows))]
        let rust_command = [
            "sh",
            "-c",
            r#"command -v cargo >/dev/null; printf '%s' "$CARGO_TARGET_DIR""#,
        ]
        .as_slice();
        #[cfg(windows)]
        let rust_command = [
            "cmd.exe",
            "/D",
            "/C",
            "cargo --version >NUL 2>&1 & echo %CARGO_TARGET_DIR%",
        ]
        .as_slice();
        let test_exe = std::env::current_exe().unwrap();
        #[cfg(not(windows))]
        let web_command = ["sh", "-c", "true"].as_slice();
        #[cfg(windows)]
        let web_command = ["cmd.exe", "/D", "/C", "ver"].as_slice();
        let config = format!(
            "[tests.web]\ncommand = {}\n\n[tests.rust]\ncommand = {}\n",
            json!(web_command),
            json!(rust_command),
        );
        std::fs::write(root.join("sace.toml"), config).unwrap();

        let mut config = RegistryConfig::new(dir.join("suite-data"));
        config.test_slots_per_repo = 2;
        let clock: Arc<dyn Clock> = Arc::new(SimClock::new(1_700_000_000_000));
        let registry = RepoRegistry::open(config, clock).unwrap();
        let repo_id = "warm-suites";
        let entry = registry
            .new_entry(
                repo_id,
                Some(root.clone()),
                vec![("config".into(), vec!["builtin".into()])],
            )
            .unwrap();
        registry
            .import_configured_repo(entry, &root, "seed")
            .unwrap();
        let handle = registry.open_or_get(repo_id).unwrap();

        let bare = run_tests(
            &handle,
            "bare",
            &json!({ "command": test_exe, "args": ["--list"] }),
        );
        let web = run_tests(&handle, "web", &json!({ "suite": "web" }));
        let rust = run_tests(&handle, "rust", &json!({ "suite": "rust" }));
        let rust_again = run_tests(&handle, "rust-again", &json!({ "suite": "rust" }));

        let bare_workspace = warm_workspace(&bare);
        let rust_workspace = warm_workspace(&rust);
        assert_eq!(bare_workspace, warm_workspace(&web));
        assert_eq!(rust_workspace, warm_workspace(&rust_again));
        assert_eq!(web["result"]["workspace_sync"]["state"], json!("warm"));
        assert_eq!(
            rust_again["result"]["workspace_sync"]["state"],
            json!("warm")
        );
        assert_ne!(rust_workspace, bare_workspace);
        assert_eq!(
            rust["result"]["stdout"].as_str().unwrap().trim(),
            slot_target_dir(Some(&root), 0).to_string_lossy(),
        );

        drop(handle);
        drop(registry);
        let _ = std::fs::remove_dir_all(bare_workspace);
        let _ = std::fs::remove_dir_all(rust_workspace);
        let _ = std::fs::remove_dir_all(dir);
    }

    #[cfg(unix)]
    #[test]
    fn concurrent_non_cargo_runs_get_distinct_warm_workspaces() {
        let (_reg, handle, dir) = slotted_repo("non-cargo-overlap", 1);
        let meet = dir.join("meet");
        std::fs::create_dir_all(&meet).unwrap();
        let first = spawn_run(&handle, "first", held_script(&meet, "1", false));
        let second = spawn_run(&handle, "second", held_script(&meet, "2", false));
        wait_for(&meet.join("started-1"));
        wait_for(&meet.join("started-2"));
        assert_eq!(handle.mcp().cargo_slots.available(), 1);
        assert_eq!(
            handle.mcp().other_slots.available(),
            handle.mcp().other_slots.capacity() - 2,
        );
        std::fs::write(meet.join("release"), "").unwrap();

        let first_workspace = warm_workspace(&first.recv_timeout(PATIENCE).unwrap());
        let second_workspace = warm_workspace(&second.recv_timeout(PATIENCE).unwrap());
        assert_ne!(first_workspace, second_workspace);
        let reused = run_tests(
            &handle,
            "reuse",
            &json!({ "command": "sh", "args": ["-c", "true"] }),
        );
        let reused_workspace = warm_workspace(&reused);
        assert!(reused_workspace == first_workspace || reused_workspace == second_workspace);
        assert_eq!(reused["result"]["workspace_sync"]["state"], json!("warm"));

        drop(handle);
        let _ = std::fs::remove_dir_all(first_workspace);
        let _ = std::fs::remove_dir_all(second_workspace);
        let _ = std::fs::remove_dir_all(dir);
    }

    /// Issue #82: with 2 Cargo slots, two Cargo runs execute AT THE SAME TIME (both scripts are
    /// running before either is released) in distinct per-slot target dirs, and a third waits
    /// until one of them finishes, then reuses that slot's warm dir.
    #[test]
    fn two_cargo_slots_run_two_cargo_commands_at_once_and_queue_the_third() {
        let (_reg, h, dir) = slotted_repo("two-slots", 2);
        let meet = dir.join("meet");
        std::fs::create_dir_all(&meet).unwrap();
        assert_eq!(h.mcp().cargo_slots.capacity(), 2);
        let first = spawn_run(&h, "s1", held_script(&meet, "1", true));
        let second = spawn_run(&h, "s2", held_script(&meet, "2", true));
        // Rendezvous: both commands are running while neither may finish yet.
        wait_for(&meet.join("started-1"));
        wait_for(&meet.join("started-2"));
        assert_eq!(h.mcp().cargo_slots.available(), 0);
        let third = spawn_run(&h, "s3", held_script(&meet, "3", true));
        assert!(
            third.recv_timeout(Duration::from_millis(300)).is_err(),
            "a third Cargo run finished while both Cargo slots were held"
        );
        assert!(
            !meet.join("started-3").exists(),
            "a third Cargo run started while both Cargo slots were held"
        );
        let slots: Vec<PathBuf> = (0..2).map(|i| slot_target_dir(None, i)).collect();
        let mut dirs = vec![started_dir(&meet, "1"), started_dir(&meet, "2")];
        dirs.sort();
        assert_eq!(dirs, slots, "two concurrent Cargo runs share no target dir");
        assert!(slots[0].ends_with("slot-0") && slots[1].ends_with("slot-1"));
        std::fs::write(meet.join("release"), "").unwrap();
        for run in [first, second, third] {
            assert_passed(&run.recv_timeout(PATIENCE).unwrap());
        }
        assert!(slots.contains(&started_dir(&meet, "3")));
        assert_eq!(h.mcp().cargo_slots.available(), 2);
        drop(h);
        let _ = std::fs::remove_dir_all(dir);
    }

    /// Issue #82: while every Cargo slot is held, a non-Cargo `run_tests` still completes at once
    /// (with the default Cargo target dir), whereas a Cargo run waits for a slot.
    #[test]
    fn non_cargo_runs_never_wait_for_busy_cargo_slots() {
        let (_reg, h, dir) = slotted_repo("bypass", 2);
        let held: Vec<_> = (0..2).map(|_| h.mcp().cargo_slots.acquire()).collect();
        assert_eq!(h.mcp().cargo_slots.available(), 0);
        let quick = spawn_run(
            &h,
            "n1",
            "echo ok; echo \"[$CARGO_TARGET_DIR]\"".to_string(),
        );
        let report = quick
            .recv_timeout(PATIENCE)
            .expect("a non-Cargo run must not wait for a Cargo slot");
        assert_passed(&report);
        let stdout = report["result"]["stdout"].as_str().unwrap();
        let default_dir = sace_mcp::test_runner::isolated_cargo_target_dir(None);
        assert_eq!(
            stdout,
            format!("ok\n[{}]\n", default_dir.display()),
            "non-Cargo runs keep the default target dir"
        );
        let cargo = spawn_run(
            &h,
            "c1",
            "command -v cargo >/dev/null; echo \"$CARGO_TARGET_DIR\"".to_string(),
        );
        assert!(
            cargo.recv_timeout(Duration::from_millis(300)).is_err(),
            "a Cargo run finished while every Cargo slot was held"
        );
        drop(held);
        let report = cargo.recv_timeout(PATIENCE).unwrap();
        assert_passed(&report);
        assert_eq!(
            report["result"]["stdout"].as_str().unwrap().trim(),
            slot_target_dir(None, 0).display().to_string()
        );
        drop(h);
        let _ = std::fs::remove_dir_all(dir);
    }
}

#[cfg(test)]
mod import_tests {
    use super::{
        ImportState, ImportSummary, ImportTracker, MAX_TRACKED_IMPORTS, import_fail_closed_with,
        import_repo_fail_closed, sqlite_files,
    };
    use crate::registry::{ImportOutcome, RegistryConfig, RegistryError, RepoRegistry};
    use sace_engine::{Clock, SimClock};
    use sace_model::Snapshot;
    use sace_store_sqlite::SqliteStore;
    use std::path::{Path, PathBuf};
    use std::sync::Arc;

    const T0: u64 = 1_700_000_000_000;

    fn test_dir(name: &str) -> PathBuf {
        let dir = std::env::temp_dir()
            .join("sace-import-tests")
            .join(format!("{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        dir
    }

    /// Registry under `<dir>/data` importing with the builtin config adapter, plus a source tree
    /// `<dir>/src` holding two config files.
    fn registry(name: &str) -> (Arc<SimClock>, RepoRegistry, PathBuf) {
        let dir = test_dir(name);
        let src = dir.join("src");
        std::fs::create_dir_all(&src).unwrap();
        std::fs::write(src.join("app.toml"), "[server]\nport = 8080\n").unwrap();
        std::fs::write(src.join("settings.json"), "{\"debug\": true}\n").unwrap();
        let clock = Arc::new(SimClock::new(T0));
        let shared: Arc<dyn Clock> = clock.clone();
        let mut config = RegistryConfig::new(dir.join("data"));
        config.default_adapters = vec![("config".to_string(), vec!["builtin".to_string()])];
        let reg = RepoRegistry::open(config, shared).unwrap();
        (clock, reg, src)
    }

    fn no_db_files(db: &Path) -> bool {
        sqlite_files(db).iter().all(|p| !p.exists())
    }

    fn summary(commit_id: &str) -> ImportSummary {
        ImportSummary {
            symbols: 2,
            containers: 1,
            commit_id: commit_id.to_string(),
        }
    }

    #[test]
    fn tracker_runs_one_import_per_repo_and_records_outcomes() {
        let clock = Arc::new(SimClock::new(T0));
        let tracker = Arc::new(ImportTracker::new(clock.clone()));
        assert_eq!(tracker.status("r"), None);

        let ticket = tracker.begin("r").unwrap();
        assert_eq!(ticket.repo_id(), "r");
        assert!(tracker.is_running("r"));
        assert!(
            tracker.begin("r").is_err(),
            "second import of a running repo"
        );
        let other = tracker.begin("other").unwrap();
        let running = tracker.status("r").unwrap();
        assert_eq!(running.state, ImportState::Running);
        assert_eq!((running.started_at_ms, running.finished_at_ms), (T0, None));

        clock.advance(25);
        ticket.finish(Ok(summary("c1")));
        let done = tracker.status("r").unwrap();
        assert_eq!(done.state, ImportState::Succeeded);
        assert_eq!(done.finished_at_ms, Some(T0 + 25));
        assert_eq!(done.summary, Some(summary("c1")));
        assert!(!tracker.is_running("r"));
        let json = serde_json::to_value(&done).unwrap();
        assert_eq!(json["state"], "succeeded");
        assert_eq!(json["symbols"], 2);
        assert_eq!(json["commit_id"], "c1");
        assert!(json.get("error").is_none());

        other.finish(Err("adapter exploded".to_string()));
        let failed = tracker.status("other").unwrap();
        assert_eq!(failed.state, ImportState::Failed);
        assert_eq!(failed.error.as_deref(), Some("adapter exploded"));
        assert_eq!(failed.summary, None);

        // A finished repo can be imported again (e.g. retry after a failure).
        let retry = tracker.begin("other").unwrap();
        assert!(tracker.is_running("other"));
        retry.finish(Ok(summary("c2")));
        assert_eq!(
            tracker.status("other").unwrap().state,
            ImportState::Succeeded
        );
    }

    #[test]
    fn dropped_ticket_fails_closed_instead_of_sticking_at_running() {
        let tracker = Arc::new(ImportTracker::new(Arc::new(SimClock::new(T0))));
        let ticket = tracker.begin("r").unwrap();
        let joined = std::thread::spawn(move || {
            let _held = ticket;
            panic!("import task panicked");
        })
        .join();
        assert!(joined.is_err());
        let status = tracker.status("r").unwrap();
        assert_eq!(status.state, ImportState::Failed);
        assert!(status.error.unwrap().contains("without reporting"));
        assert!(!tracker.is_running("r"));
    }

    #[test]
    fn tracker_evicts_oldest_finished_entry_never_a_running_one() {
        let clock = Arc::new(SimClock::new(T0));
        let tracker = Arc::new(ImportTracker::new(clock.clone()));
        let running = tracker.begin("running").unwrap();
        for i in 1..MAX_TRACKED_IMPORTS {
            clock.advance(1);
            tracker
                .begin(&format!("r{i}"))
                .unwrap()
                .finish(Ok(summary("c")));
        }
        assert!(tracker.status("r1").is_some());
        tracker.begin("newcomer").unwrap().finish(Ok(summary("c")));
        assert!(tracker.status("r1").is_none(), "oldest finished evicted");
        assert!(tracker.status("r2").is_some());
        assert!(tracker.is_running("running"));
        assert!(tracker.status("newcomer").is_some());
        running.finish(Ok(summary("c")));
    }

    #[test]
    fn successful_import_registers_and_reports_counts() {
        let (_clock, reg, src) = registry("ok");
        let summary = import_repo_fail_closed(&reg, "cfg", &src, "importer").unwrap();
        assert_eq!(summary.containers, 2, "{summary:?}");
        assert!(summary.symbols >= 2, "{summary:?}");
        let entry = reg.get_entry("cfg").unwrap();
        assert_eq!(entry.repo_root.as_deref(), Some(src.as_path()));
        let handle = reg.open_or_get("cfg").unwrap();
        let main = sace_engine::ObjectStore::get_ref(handle.store().as_ref(), "main").unwrap();
        assert_eq!(main, summary.commit_id);

        // A second import of a registered repo is refused and leaves it intact.
        let again = import_repo_fail_closed(&reg, "cfg", &src, "importer");
        assert!(matches!(again, Err(RegistryError::AlreadyRegistered(_))));
        assert!(reg.get_entry("cfg").is_some());
        assert!(entry.db_path.exists());
    }

    #[test]
    fn adapter_failure_registers_nothing_and_leaves_no_db() {
        let (_clock, reg, src) = registry("adapter-fail");
        let missing = src.join("does-not-exist");
        let err = import_repo_fail_closed(&reg, "cfg", &missing, "importer").unwrap_err();
        assert!(matches!(err, RegistryError::Adapter(_)), "{err}");
        assert!(reg.get_entry("cfg").is_none());
        assert!(no_db_files(&reg.db_path_for("cfg").unwrap()));
        // The failure does not poison the id: a correct retry succeeds.
        import_repo_fail_closed(&reg, "cfg", &src, "importer").unwrap();
    }

    #[test]
    fn failure_after_writing_the_db_rolls_back_registration_and_files() {
        let (_clock, reg, src) = registry("late-fail");
        let db = reg.db_path_for("cfg").unwrap();
        let err = import_fail_closed_with(&reg, "cfg", || {
            // The root commit lands and the repo is registered, then the import still fails.
            reg.import_snapshot(
                reg.new_entry("cfg", Some(src.clone()), Vec::new()).unwrap(),
                "importer",
                Snapshot::default(),
            )?;
            assert!(db.exists());
            Err(RegistryError::Adapter("late failure".to_string()))
        })
        .unwrap_err();
        assert!(matches!(err, RegistryError::Adapter(_)));
        assert!(
            reg.get_entry("cfg").is_none(),
            "never registered as healthy"
        );
        assert!(no_db_files(&db), "half-imported DB removed");
        let retry = import_repo_fail_closed(&reg, "cfg", &src, "importer").unwrap();
        assert!(retry.symbols >= 2);
    }

    #[test]
    fn unreadable_import_result_is_rolled_back() {
        let (_clock, reg, _src) = registry("bad-count");
        let db = reg.db_path_for("cfg").unwrap();
        let err = import_fail_closed_with(&reg, "cfg", || {
            let outcome = reg.import_snapshot(
                reg.new_entry("cfg", None, Vec::new()).unwrap(),
                "importer",
                Snapshot::default(),
            )?;
            Ok(ImportOutcome {
                commit_id: "c_missing".to_string(),
                ..outcome
            })
        })
        .unwrap_err();
        assert!(err.to_string().contains("unreadable"), "{err}");
        assert!(reg.get_entry("cfg").is_none());
        assert!(no_db_files(&db));
    }

    #[test]
    fn preexisting_db_is_never_deleted_by_a_failed_import() {
        let (_clock, reg, src) = registry("preexisting");
        let db = reg.db_path_for("cfg").unwrap();
        std::fs::create_dir_all(db.parent().unwrap()).unwrap();
        drop(SqliteStore::open(&db, 4).unwrap());
        assert!(db.exists());
        let err = import_fail_closed_with(&reg, "cfg", || {
            Err(RegistryError::Adapter("boom".to_string()))
        })
        .unwrap_err();
        assert!(matches!(err, RegistryError::Adapter(_)));
        assert!(db.exists(), "operator-owned DB kept");
        assert!(reg.get_entry("cfg").is_none());
        // An already-registered repo is refused before the import even runs.
        reg.register_repo(reg.new_entry("live", Some(src), Vec::new()).unwrap())
            .unwrap();
        let refused = import_fail_closed_with(&reg, "live", || unreachable!("must not run"));
        assert!(matches!(refused, Err(RegistryError::AlreadyRegistered(_))));
        assert!(reg.get_entry("live").is_some());
    }
}

/// Stable `run_tests` workspace of slot `index` of repo `repo_id` (root `repo_root`, issue
/// #93): [`slot_workspace_dir_in`] the slot's target-dir base ([`slot_target_dir`]), outside
/// `repo_root`. Every run holding the slot is delta-synced into this SAME path, so the
/// workspace's absolute paths (and with them Cargo's fingerprints of every path dependency) stay
/// stable and builds stay incremental.
pub fn slot_workspace_dir(
    repo_root: Option<&std::path::Path>,
    repo_id: &str,
    index: usize,
) -> std::path::PathBuf {
    slot_workspace_dir_in(
        &sace_mcp::test_runner::isolated_cargo_target_dir(repo_root),
        repo_id,
        std::process::id(),
        index,
    )
}

#[cfg(test)]
mod slot_workspace_dir_tests {
    use super::{path_key, slot_target_dir, slot_workspace_dir, slot_workspace_dir_in};
    use std::path::Path;

    #[test]
    fn each_cargo_slot_gets_its_own_stable_workspace_outside_repo_root() {
        let root = Path::new("/tmp/sace-slot-ws-repo");
        let zero = slot_workspace_dir(Some(root), "repo", 0);
        assert_ne!(
            zero,
            slot_workspace_dir(Some(root), "repo", 1),
            "two slots share one"
        );
        assert_eq!(
            zero,
            slot_workspace_dir(Some(root), "repo", 0),
            "not stable"
        );
        assert!(!zero.starts_with(root), "slot workspace inside repo_root");
        assert_eq!(zero.parent(), slot_target_dir(Some(root), 0).parent());
        assert_ne!(zero, slot_target_dir(Some(root), 0));
    }

    #[test]
    fn repos_and_processes_sharing_one_base_never_share_a_slot_workspace() {
        let base = Path::new("/warm/target");
        let a = slot_workspace_dir_in(base, "repo-a", 7, 0);
        assert_eq!(a, base.join("workspace-repo-a-p7-slot-0"));
        assert_ne!(
            a,
            slot_workspace_dir_in(base, "repo-b", 7, 0),
            "two repos share one"
        );
        assert_ne!(
            a,
            slot_workspace_dir_in(base, "repo-a", 8, 0),
            "two processes share one"
        );
        // Ids that are not path-safe stay ONE segment and never collide with a safe id.
        let odd = slot_workspace_dir_in(base, "../x/y z", 7, 0);
        assert_eq!(odd.parent(), Some(base));
        assert_eq!(path_key("../x/y z"), "%2E%2E%2Fx%2Fy%20z");
        assert_ne!(path_key("a%2Fb"), path_key("a/b"));
    }
}

/// `<base>/workspace-<repo key>-p<pid>-slot-<index>`. A slot index is exclusive only within ONE
/// repo of ONE server process, and `base` is shared by every repo when `SACE_CARGO_TARGET_DIR`
/// is set (or when repos share a root, or have none), so the name carries both the repo id
/// (percent-encoded, [`path_key`]: injective and path-safe) and the PID: no two repos or
/// processes ever sync into each other's workspace (a restart costs one cold build per slot).
pub fn slot_workspace_dir_in(
    base: &std::path::Path,
    repo_id: &str,
    pid: u32,
    index: usize,
) -> std::path::PathBuf {
    base.join(format!(
        "workspace-{}-p{pid}-slot-{index}",
        path_key(repo_id)
    ))
}

/// `raw` as ONE path-safe file-name segment: ASCII alphanumerics, `-` and `_` as they are, every
/// other byte as `%XX` (injective, so distinct ids never share a key).
fn path_key(raw: &str) -> String {
    let mut key = String::with_capacity(raw.len());
    for byte in raw.bytes() {
        if byte.is_ascii_alphanumeric() || byte == b'-' || byte == b'_' {
            key.push(char::from(byte));
        } else {
            key.push('%');
            for nibble in [byte >> 4, byte & 0x0f] {
                let digit = char::from_digit(u32::from(nibble), 16).unwrap_or('0');
                key.push(digit.to_ascii_uppercase());
            }
        }
    }
    key
}

/// Advisory-only state, published after a durable begin or stage has succeeded.
struct TxPresence {
    session_tag: String,
    branch: String,
    intent: Option<String>,
    symbol_ids: BTreeSet<String>,
    containers: BTreeSet<String>,
}

mod presence {
    use std::collections::{BTreeMap, BTreeSet};

    use sace_engine::ObjectStore;
    use serde_json::{Value, json};

    use super::{McpInner, RepoHandle, TxHandle, TxPresence, no_warnings};

    fn sanitize_tx_intent(raw: &str) -> Option<String> {
        if raw.contains(crate::auth::TOKEN_PREFIX) || raw.contains("s1.") {
            return None;
        }
        let intent: String = raw
            .chars()
            .map(|c| if c.is_whitespace() { ' ' } else { c })
            .filter(|c| {
                !c.is_control()
                    && !matches!(
                        *c,
                        '\u{200b}'..='\u{200f}'
                            | '\u{202a}'..='\u{202e}'
                            | '\u{2060}'..='\u{206f}'
                            | '\u{feff}'
                    )
            })
            .skip_while(|c| *c == ' ')
            .take(120)
            .collect();
        (!intent.trim_end().is_empty()).then(|| intent.trim_end().to_owned())
    }

    pub(super) fn staged_container_paths(
        store: &dyn ObjectStore,
        tx: &TxHandle,
    ) -> BTreeSet<String> {
        let ids = tx
            .writes
            .values()
            .map(|symbol| symbol.container_id.clone())
            .chain(tx.order_touched.iter().cloned())
            .chain(tx.container_bases.keys().cloned())
            .chain(tx.deleted_containers.iter().cloned())
            .collect::<BTreeSet<_>>();
        let base = if ids.is_empty() {
            BTreeMap::new()
        } else {
            store
                .get_containers_in_snapshot(&tx.base_snapshot_id, &ids)
                .unwrap_or_default()
        };
        base.into_values()
            .map(|container| container.path_meta)
            .chain(
                tx.container_writes
                    .values()
                    .map(|container| container.path_meta.clone()),
            )
            .collect()
    }

    fn presence_intent(presence: &TxPresence) -> &str {
        presence
            .intent
            .as_deref()
            .or_else(|| presence.containers.first().map(String::as_str))
            .unwrap_or("No staged changes")
    }

    fn sibling_presences(inner: &McpInner, tx_id: u64) -> impl Iterator<Item = &TxPresence> {
        let own = inner
            .presence
            .get(&tx_id)
            .filter(|_| inner.server.commit_engine().active_tx(tx_id).is_some());
        inner.presence.iter().filter_map(move |(id, sibling)| {
            (*id != tx_id
                && own.is_some_and(|own| own.branch == sibling.branch)
                && inner.server.commit_engine().active_tx(*id).is_some())
            .then_some(sibling)
        })
    }

    pub(super) fn active_sibling_summaries(inner: &McpInner, tx_id: u64) -> Vec<Value> {
        sibling_presences(inner, tx_id)
            .take(8)
            .map(|sibling| {
                json!({
                    "session_id": sibling.session_tag,
                    "intent": presence_intent(sibling),
                    "containers": sibling.containers.iter().take(4).collect::<Vec<_>>(),
                    "staged_count": sibling.symbol_ids.len(),
                })
            })
            .collect()
    }

    pub(super) fn tx_presence(
        tx: &TxHandle,
        session_key: &str,
        intent: Option<&str>,
        containers: BTreeSet<String>,
    ) -> TxPresence {
        TxPresence {
            session_tag: crate::session_token::session_tag(session_key),
            branch: tx.target_ref.clone(),
            intent: intent.and_then(sanitize_tx_intent),
            symbol_ids: tx.writes.keys().cloned().collect(),
            containers,
        }
    }

    #[cfg(test)]
    #[test]
    fn presence_intents_are_bounded_display_text() {
        assert_eq!(
            sanitize_tx_intent("\n Fix\tstaging\u{202e} "),
            Some("Fix staging".into())
        );
        assert_eq!(sanitize_tx_intent(&"é".repeat(121)), Some("é".repeat(120)));
        assert_eq!(sanitize_tx_intent(" \u{0000} "), None);
        assert_eq!(sanitize_tx_intent("Token sace_tok_example"), None);
        assert_eq!(sanitize_tx_intent("Session s1.example"), None);
    }

    pub(super) fn in_flight_overlaps(
        inner: &McpInner,
        tx_id: u64,
        changed: &BTreeSet<String>,
    ) -> Vec<sace_engine::warnings::InFlightOverlap> {
        if changed.is_empty() {
            return Vec::new();
        }
        sibling_presences(inner, tx_id)
            .flat_map(|sibling| {
                changed.intersection(&sibling.symbol_ids).map(move |id| {
                    sace_engine::warnings::InFlightOverlap {
                        symbol_id: id.clone(),
                        sibling_session_id: sibling.session_tag.clone(),
                        sibling_intent: presence_intent(sibling).to_owned(),
                        hint: "Coordinate with this session before running tests or committing."
                            .into(),
                    }
                })
            })
            .take(5)
            .collect()
    }

    /// Explicit stage targets include writes that repeat a transaction's existing version.
    pub(super) fn staged_symbol_arguments<'a>(tool: &str, args: &'a Value) -> BTreeSet<&'a str> {
        let target = |tool, args: &'a Value| match tool {
            "write_symbol" | "replace_in_symbol" | "delete_symbol" | "rename_symbol"
            | "move_symbol" => args.get("symbol_id").and_then(Value::as_str),
            _ => None,
        };
        if tool == "stage_batch" {
            args["ops"]
                .as_array()
                .into_iter()
                .flatten()
                .filter_map(|op| target(op["op"].as_str()?, op))
                .collect()
        } else {
            target(tool, args).into_iter().collect()
        }
    }

    pub(super) fn with_overlap_warnings(mut warnings: Value, overlaps: &Value) -> Value {
        if overlaps.is_array() {
            if !warnings.is_object() {
                warnings = no_warnings();
            }
            warnings["in_flight_overlap"] = overlaps.clone();
        }
        warnings
    }

    impl RepoHandle {
        pub(crate) fn active_tx_siblings(&self, tx_id: u64) -> Vec<Value> {
            active_sibling_summaries(&self.mcp().lock(), tx_id)
        }
    }
}

/// Sliding-window hot-symbol contention diagnostics (#197).
mod hot_symbol {
    use super::{BTreeMap, PoisonError, RepoHandle, Value, json};
    use sace_engine::ObjectStore;

    const WINDOW_MS: u64 = 5 * 60 * 1000;
    const MAX_KEYS: usize = 512;
    const HOT_THRESHOLD: usize = 2;
    const MAX_DIFF_PREVIEW_CHARS: usize = 1_500;
    const GUIDANCE: &str = "This symbol hit repeated concurrent write conflicts; inspect head_diff_preview, land smaller slices, or split the hot symbol into smaller functions/entries.";

    #[derive(Default)]
    pub(super) struct HotSymbolTracker {
        entries: BTreeMap<(String, String), Vec<(u64, String)>>,
    }

    impl HotSymbolTracker {
        pub(super) fn record(
            &mut self,
            now_ms: u64,
            branch: &str,
            symbol_id: &str,
            session_tag: &str,
        ) -> (usize, String) {
            let cutoff = now_ms.saturating_sub(WINDOW_MS);
            self.entries.retain(|_, hits| {
                hits.retain(|(ts, _)| *ts >= cutoff);
                !hits.is_empty()
            });
            while self.entries.len() >= MAX_KEYS {
                let Some(oldest_key) = self
                    .entries
                    .iter()
                    .min_by_key(|(_, hits)| hits.last().map_or(0, |(ts, _)| *ts))
                    .map(|(k, _)| k.clone())
                else {
                    break;
                };
                self.entries.remove(&oldest_key);
            }
            let hits = self
                .entries
                .entry((branch.to_owned(), symbol_id.to_owned()))
                .or_default();
            let previous_writer = hits
                .iter()
                .rev()
                .find(|(_, tag)| tag != session_tag)
                .map_or_else(|| session_tag.to_owned(), |(_, tag)| tag.clone());
            hits.push((now_ms, session_tag.to_owned()));
            (hits.len(), previous_writer)
        }
    }

    fn bounded_diff_preview(base_body: Option<&str>, head_body: Option<&str>) -> String {
        let mut out = String::new();
        let base_lines: Vec<&str> = base_body.unwrap_or_default().lines().collect();
        let head_lines: Vec<&str> = head_body.unwrap_or_default().lines().collect();
        let max_len = base_lines.len().max(head_lines.len());
        for idx in 0..max_len {
            let b = base_lines.get(idx).copied();
            let h = head_lines.get(idx).copied();
            if b == h {
                continue;
            }
            if let Some(line) = b {
                out.push('-');
                out.push_str(line);
                out.push('\n');
            }
            if let Some(line) = h {
                out.push('+');
                out.push_str(line);
                out.push('\n');
            }
            if out.chars().count() >= MAX_DIFF_PREVIEW_CHARS {
                break;
            }
        }
        if out.chars().count() > MAX_DIFF_PREVIEW_CHARS {
            out = out.chars().take(MAX_DIFF_PREVIEW_CHARS).collect();
            out.push_str("\n... [truncated]");
        }
        out
    }

    impl RepoHandle {
        pub(super) fn record_hot_symbol_conflicts(
            &self,
            session_key: &str,
            branch: &str,
            base_snapshot_id: &str,
            symbols: &[String],
        ) -> Option<Value> {
            let now_ms = self.mcp().clock.now_ms();
            let session_tag = crate::session_token::session_tag(session_key);
            let mut tracker = self
                .mcp()
                .hot_symbols
                .lock()
                .unwrap_or_else(PoisonError::into_inner);
            let mut hottest: Option<(String, usize, String)> = None;
            for sid in symbols {
                let (count, writer) = tracker.record(now_ms, branch, sid, &session_tag);
                if count >= HOT_THRESHOLD
                    && hottest.as_ref().is_none_or(|(_, best, _)| count > *best)
                {
                    hottest = Some((sid.clone(), count, writer));
                }
            }
            drop(tracker);
            let (symbol_id, conflicts_in_window, recent_writer_session) = hottest?;
            let store = self.store();
            let base_body = store
                .get_symbol_in_snapshot(base_snapshot_id, &symbol_id)
                .ok()
                .flatten()
                .map(|sv| sv.body);
            let head_body = store
                .get_ref(branch)
                .ok()
                .and_then(|cid| store.get_commit(&cid).ok())
                .and_then(|c| {
                    store
                        .get_symbol_in_snapshot(&c.snapshot_id, &symbol_id)
                        .ok()
                        .flatten()
                })
                .map(|sv| sv.body);
            let head_diff_preview =
                bounded_diff_preview(base_body.as_deref(), head_body.as_deref());
            Some(json!({
                "symbol_id": symbol_id,
                "conflicts_in_window": conflicts_in_window,
                "recent_writer_session": recent_writer_session,
                "head_diff_preview": head_diff_preview,
                "guidance": GUIDANCE,
            }))
        }
    }

    #[cfg(test)]
    mod tests {
        use super::{HotSymbolTracker, MAX_DIFF_PREVIEW_CHARS, WINDOW_MS, bounded_diff_preview};

        #[test]
        fn tracker_counts_within_sliding_window_and_expires_old_hits() {
            let mut tracker = HotSymbolTracker::default();
            let (c1, w1) = tracker.record(1_000, "main", "sym_hot", "sess_a");
            assert_eq!((c1, w1.as_str()), (1, "sess_a"));
            let (c2, w2) = tracker.record(2_000, "main", "sym_hot", "sess_b");
            assert_eq!((c2, w2.as_str()), (2, "sess_a"));
            let (c3, w3) = tracker.record(2_000 + WINDOW_MS + 1, "main", "sym_hot", "sess_c");
            assert_eq!((c3, w3.as_str()), (1, "sess_c"));
        }

        #[test]
        fn diff_preview_is_concise_and_bounded() {
            let base = "fn f() { old(); }\n".repeat(200);
            let head = "fn f() { new(); }\n".repeat(200);
            let preview = bounded_diff_preview(Some(&base), Some(&head));
            assert!(preview.contains("-fn f() { old(); }"));
            assert!(preview.contains("+fn f() { new(); }"));
            assert!(preview.chars().count() <= MAX_DIFF_PREVIEW_CHARS + 20);
        }
    }
}

/// A checked-out workspace and its runner state. Keep the lease across command execution.
struct WarmTestSlot<'a> {
    _lease: TestSlot<'a>,
    workspace: std::path::PathBuf,
    state: sace_mcp::test_runner::WarmSlot,
    cargo_target: Option<std::path::PathBuf>,
}

pub(crate) mod queued_tests {
    //! Hosted `run_tests { queue_on_busy: true }` (Model `test_gate.qnt`): a staged tx's test
    //! waits in this repo's FIFO instead of failing on a busy lane, and its commit is gated on a
    //! passing result for exactly the staged revision and base snapshot.
    //!
    //! - The queue is owned by the [`crate::registry::RepoHandle`] (no process-global map) and
    //!   dropped with it.
    //! - The fail-closed gate is a row of the repo DB's `tx_test_gates`, written before the job
    //!   is acknowledged and deleted in the same `SQLite` transaction that closes the tx: a
    //!   restart loses the in-memory result but never the gate.
    //! - ONE dispatcher thread per busy repo starts waiting jobs in FIFO order as capacity
    //!   frees up. It sleeps on the lane scheduler's [`crate::scheduler::CapacitySignal`]
    //!   (raised by every released test slot, budget permit, pressure change and enqueue), never
    //!   on a polling timer, and runs each admitted job on a scoped thread that holds its slot.

    use std::collections::{BTreeMap, VecDeque};
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
    use std::time::{Duration, Instant};

    use sace_engine::{Clock, ObjectStore};
    use sace_store_sqlite::SqliteStore;
    use serde_json::{Value, json};

    /// Jobs of one repo waiting for capacity at once; more get `test_queue_full`.
    const MAX_WAITING: usize = 64;
    const MAX_PENDING_AGE: Duration = Duration::from_mins(15);
    const MAX_RESULT_AGE: Duration = Duration::from_mins(15);
    const MAX_WAIT_MS: u64 = 20_000;

    #[expect(
        clippy::disallowed_methods,
        reason = "operational test-queue timeouts only; never used for engine decisions or snapshot IDs"
    )]
    fn monotonic_now() -> Instant {
        Instant::now()
    }

    #[derive(Clone, Copy, Debug, Eq, PartialEq)]
    pub(super) enum Status {
        Queued,
        Running,
        Passed,
        Failed,
        Stale,
        Expired,
    }

    impl Status {
        fn name(self) -> &'static str {
            match self {
                Self::Queued => "queued",
                Self::Running => "running",
                Self::Passed => "passed",
                Self::Failed => "failed",
                Self::Stale => "stale",
                Self::Expired => "expired",
            }
        }

        fn pending(self) -> bool {
            matches!(self, Self::Queued | Self::Running)
        }
    }

    #[derive(Clone, Debug)]
    pub(super) struct JobKey {
        pub(super) id: String,
        pub(super) tx_id: u64,
        pub(super) revision: String,
        pub(super) owner: String,
        pub(super) request: String,
        created: Instant,
    }

    #[derive(Debug)]
    struct Job {
        key: JobKey,
        status: Status,
        test: Option<Value>,
        updated: Instant,
    }

    impl Job {
        fn expired(&self) -> bool {
            match self.status {
                Status::Queued => {
                    monotonic_now().duration_since(self.key.created) >= MAX_PENDING_AGE
                }
                Status::Running => false,
                _ => monotonic_now().duration_since(self.updated) >= MAX_RESULT_AGE,
            }
        }

        fn result(&self) -> Value {
            let mut result = json!({
                "status": self.status.name(),
                "job_id": self.key.id,
                "tx_id": self.key.tx_id,
            });
            if let Some(test) = &self.test {
                if let Some(snapshot) = test.get("snapshot_id") {
                    result["snapshot_id"] = snapshot.clone();
                }
                result["test"] = test.clone();
            }
            result
        }
    }

    /// A registered job waiting in the FIFO for a test slot and an admission permit.
    #[derive(Debug)]
    struct Waiting {
        key: JobKey,
        args: Value,
        class: crate::scheduler::TestClass,
        is_cargo: bool,
        queued_at: Instant,
    }

    #[derive(Debug, Default)]
    struct State {
        next_id: u64,
        jobs_by_tx: BTreeMap<u64, Job>,
        /// FIFO of registered jobs not yet started.
        waiting: VecDeque<Waiting>,
        /// A dispatcher thread is alive and will look at `waiting` again.
        dispatching: bool,
    }

    /// A passing queued test a commit may rely on: the job and the snapshot it tested, which
    /// becomes the commit's [`crate::compiler_pool::CommitPreconditions`].
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub(crate) struct GatePass {
        pub(crate) job_id: String,
        pub(crate) tested_snapshot: String,
    }

    /// One repo's queued test jobs plus its durable gates (`tx_test_gates` in the repo DB).
    #[derive(Debug)]
    pub(crate) struct Queue {
        state: Mutex<State>,
        changed: Condvar,
        gates: Arc<SqliteStore>,
    }

    impl Queue {
        /// A queue whose gates live in `gates` (the repo DB's durable-tx connection).
        pub(crate) fn new(gates: Arc<SqliteStore>) -> Self {
            Self {
                state: Mutex::new(State::default()),
                changed: Condvar::new(),
                gates,
            }
        }

        fn lock(&self) -> MutexGuard<'_, State> {
            self.state.lock().unwrap_or_else(PoisonError::into_inner)
        }

        /// `true` while `tx_id` holds a durable gate. An unreadable gate table counts as gated
        /// (fail closed): the commit then needs a fresh passing test.
        pub(super) fn has_gate(&self, tx_id: u64) -> bool {
            self.gates
                .get_tx_test_gate(tx_id)
                .map_or(true, |gate| gate.is_some())
        }

        pub(super) fn existing(
            &self,
            tx_id: u64,
            owner: &str,
            revision: &str,
            request: &str,
        ) -> Option<Value> {
            let state = self.lock();
            let job = state.jobs_by_tx.get(&tx_id)?;
            (job.key.owner == owner
                && job.key.revision == revision
                && job.key.request == request
                && job.status.pending()
                && !job.expired())
            .then(|| job.result())
        }

        /// Register a job for `tx_id`'s staged `revision` on `base_snapshot`. The durable gate
        /// is written BEFORE the job is acknowledged: a process restart loses its in-flight
        /// work, but a recovered durable tx can never land it untested.
        pub(super) fn register(
            &self,
            tx_id: u64,
            owner: &str,
            revision: String,
            base_snapshot: &str,
            request: String,
        ) -> Result<JobKey, sace_engine::StoreError> {
            let mut state = self.lock();
            self.gates.set_tx_test_gate(tx_id, base_snapshot)?;
            state.jobs_by_tx.retain(|_, job| !job.expired());
            state.next_id += 1;
            let id = sace_model::content_hash(&(
                tx_id,
                owner,
                state.next_id,
                sace_mcp::SystemClock.now_ms(),
            ));
            let key = JobKey {
                id,
                tx_id,
                revision,
                owner: owner.to_owned(),
                request,
                created: monotonic_now(),
            };
            state.waiting.retain(|waiting| waiting.key.tx_id != tx_id);
            state.jobs_by_tx.insert(
                tx_id,
                Job {
                    key: key.clone(),
                    status: Status::Queued,
                    test: None,
                    updated: monotonic_now(),
                },
            );
            self.changed.notify_all();
            Ok(key)
        }

        pub(super) fn update(&self, key: &JobKey, status: Status, result: Option<Value>) {
            let mut state = self.lock();
            if let Some(job) = state.jobs_by_tx.get_mut(&key.tx_id)
                && job.key.id == key.id
            {
                job.status = status;
                job.test = result;
                job.updated = monotonic_now();
                self.changed.notify_all();
            }
        }

        fn start(&self, key: &JobKey) -> bool {
            let mut state = self.lock();
            let Some(job) = state.jobs_by_tx.get_mut(&key.tx_id) else {
                return false;
            };
            if job.key.id != key.id || job.status != Status::Queued {
                return false;
            }
            let expired = job.expired();
            job.status = if expired {
                Status::Expired
            } else {
                Status::Running
            };
            job.updated = monotonic_now();
            self.changed.notify_all();
            !expired
        }

        pub(super) fn is_current(&self, key: &JobKey) -> bool {
            Self::current(&self.lock(), key)
        }

        fn current(state: &State, key: &JobKey) -> bool {
            state
                .jobs_by_tx
                .get(&key.tx_id)
                .is_some_and(|job| job.key.id == key.id && job.status.pending() && !job.expired())
        }

        pub(super) fn status(&self, owner: &str, id: &str, wait_ms: u64) -> Option<Value> {
            let deadline = monotonic_now() + Duration::from_millis(wait_ms.min(MAX_WAIT_MS));
            let mut state = self.lock();
            loop {
                let job = state
                    .jobs_by_tx
                    .values()
                    .find(|job| job.key.id == id && job.key.owner == owner)?;
                let now = monotonic_now();
                if job.expired() {
                    return Some(json!({"status":"expired", "job_id":id, "tx_id":job.key.tx_id}));
                }
                if !job.status.pending() || now >= deadline {
                    return Some(job.result());
                }
                state = self
                    .changed
                    .wait_timeout(state, deadline - now)
                    .unwrap_or_else(PoisonError::into_inner)
                    .0;
            }
        }

        /// May `tx_id` (staged `revision` on `base_snapshot`) commit? `Ok(None)`: ungated.
        /// `Ok(Some(pass))`: gated and its passing test covers exactly this revision and base;
        /// the commit must then land on `pass.tested_snapshot` (checked atomically in Phase 2).
        /// `Err`: a `test_pending` / `test_stale` / `test_gate_failed` refusal.
        pub(super) fn commit_gate(
            &self,
            tx_id: u64,
            revision: &str,
            base_snapshot: &str,
        ) -> Result<Option<GatePass>, Value> {
            let state = self.lock();
            let gate = self.gates.get_tx_test_gate(tx_id).map_err(|error| {
                json!({
                    "code":"test_gate_failed", "tx_id":tx_id, "tx_alive":true,
                    "error":format!("Could not read the test gate: {error}")
                })
            })?;
            let job = match (state.jobs_by_tx.get(&tx_id), &gate) {
                (Some(job), _) => job,
                (None, Some(_)) => {
                    return Err(json!({
                        "code":"test_stale", "tx_id":tx_id, "tx_alive":true,
                        "error":"The queued test result expired or the server restarted. Re-run the test before committing."
                    }));
                }
                (None, None) => return Ok(None),
            };
            let code = if job.key.revision != revision || job.expired() {
                "test_stale"
            } else if job.status.pending() {
                "test_pending"
            } else if job.status == Status::Passed {
                match gate {
                    Some(tested_snapshot) if tested_snapshot == base_snapshot => {
                        return Ok(Some(GatePass {
                            job_id: job.key.id.clone(),
                            tested_snapshot,
                        }));
                    }
                    // A gate for another base (or none left): fail closed.
                    _ => "test_stale",
                }
            } else if job.status == Status::Stale || job.status == Status::Expired {
                "test_stale"
            } else {
                "test_gate_failed"
            };
            Err(json!({
                "code": code, "job_id":job.key.id, "tx_id":tx_id, "tx_alive":true,
                "error":"The staged transaction needs a passing test result for its current revision."
            }))
        }

        /// `tx_id` ended (commit, abort, expiry): forget its job and clear its gate.
        pub(super) fn close(&self, tx_id: u64) {
            let mut state = self.lock();
            state.jobs_by_tx.remove(&tx_id);
            state.waiting.retain(|waiting| waiting.key.tx_id != tx_id);
            if let Err(error) = self.gates.clear_tx_test_gate(tx_id) {
                // Fail closed: a leftover gate only ever refuses a commit, and the tx row's
                // close (or the next repo open) prunes it.
                eprintln!("sace-server: clearing the test gate of tx {tx_id} failed: {error}");
            }
            self.changed.notify_all();
        }

        /// `false` once [`MAX_WAITING`] jobs wait for capacity.
        fn has_room(&self) -> bool {
            self.lock().waiting.len() < MAX_WAITING
        }

        /// Append `waiting` to the FIFO; `None` when [`MAX_WAITING`] jobs already wait.
        /// `Some(true)` when the caller must start a dispatcher (none is alive).
        fn enqueue(&self, waiting: Waiting) -> Option<bool> {
            let mut state = self.lock();
            if state.waiting.len() >= MAX_WAITING {
                return None;
            }
            state.waiting.push_back(waiting);
            let start = !state.dispatching;
            state.dispatching = true;
            Some(start)
        }

        /// Drop waiting jobs that no longer cover their tx (expired, superseded, closed),
        /// marking expired ones. Returns the FIFO's jobs in order, or `None` (and retires the
        /// dispatcher) once nothing waits and nothing runs.
        fn plan(&self, running: usize) -> Option<Vec<(JobKey, bool, crate::scheduler::TestClass)>> {
            let mut guard = self.lock();
            let state = &mut *guard;
            let mut expired = Vec::new();
            let jobs = &mut state.jobs_by_tx;
            state.waiting.retain(|waiting| {
                let Some(job) = jobs.get_mut(&waiting.key.tx_id) else {
                    return false;
                };
                if job.key.id != waiting.key.id || job.status != Status::Queued {
                    return false;
                }
                if job.expired() {
                    job.status = Status::Expired;
                    job.updated = monotonic_now();
                    expired.push(waiting.key.id.clone());
                    return false;
                }
                true
            });
            if !expired.is_empty() {
                self.changed.notify_all();
            }
            if state.waiting.is_empty() && running == 0 {
                state.dispatching = false;
                return None;
            }
            Some(
                state
                    .waiting
                    .iter()
                    .map(|waiting| (waiting.key.clone(), waiting.is_cargo, waiting.class))
                    .collect(),
            )
        }

        /// Remove job `key` from the FIFO for starting; `None` when it is no longer waiting.
        fn take_waiting(&self, key: &JobKey) -> Option<Waiting> {
            let mut state = self.lock();
            let index = state
                .waiting
                .iter()
                .position(|waiting| waiting.key.id == key.id)?;
            state.waiting.remove(index)
        }

        /// Expire every waiting job (the server is shutting down).
        fn expire_waiting(&self) {
            let mut state = self.lock();
            let keys: Vec<JobKey> = state.waiting.drain(..).map(|w| w.key).collect();
            for key in keys {
                if let Some(job) = state.jobs_by_tx.get_mut(&key.tx_id)
                    && job.key.id == key.id
                {
                    job.status = Status::Expired;
                    job.updated = monotonic_now();
                }
            }
            self.changed.notify_all();
        }

        /// How long the dispatcher may sleep without a capacity event: until the oldest
        /// waiting job would expire (so it is reported `expired` on time).
        fn idle_timeout(&self) -> Duration {
            let now = monotonic_now();
            self.lock()
                .waiting
                .iter()
                .map(|waiting| {
                    (waiting.key.created + MAX_PENDING_AGE).saturating_duration_since(now)
                })
                .min()
                .unwrap_or(MAX_PENDING_AGE)
                .max(Duration::from_millis(1))
        }
    }

    /// A free slot of the lane `is_cargo` selects, when one is free right now.
    fn try_test_slot(
        handle: &crate::registry::RepoHandle,
        is_cargo: bool,
    ) -> Option<super::WarmTestSlot<'_>> {
        let runtime = handle.mcp();
        let pool = if is_cargo {
            &runtime.cargo_slots
        } else {
            &runtime.other_slots
        };
        let index = pool.free_slots().pop_first()?;
        let lease = super::TestSlot { pool, index };
        Some(super::warm_test_slot(
            runtime.repo_root.as_deref(),
            handle.repo_id(),
            is_cargo,
            lease,
        ))
    }

    /// The dispatcher of `handle`'s FIFO: starts every waiting job capacity admits, in order,
    /// then sleeps on the capacity signal until something is released (or the oldest waiting
    /// job is due to expire). Exits once nothing waits and nothing runs.
    fn dispatch(handle: &crate::registry::RepoHandle) {
        let queue = handle.test_queue();
        let runtime = handle.mcp();
        let signal = Arc::clone(runtime.scheduler().capacity_signal());
        let running = AtomicUsize::new(0);
        std::thread::scope(|scope| {
            loop {
                // Read the generation BEFORE probing: a release in between is never lost.
                let seen = signal.generation();
                let Some(fifo) = queue.plan(running.load(Ordering::Acquire)) else {
                    return;
                };
                for (key, is_cargo, class) in fifo {
                    let Some(reservation) = runtime.reserve_test_target() else {
                        queue.expire_waiting();
                        break;
                    };
                    let pool = if is_cargo {
                        &runtime.cargo_slots
                    } else {
                        &runtime.other_slots
                    };
                    // Probe without side effects first, so a lane that cannot run never takes
                    // (and re-releases, re-signalling) the other resource.
                    if pool.available() == 0 {
                        continue;
                    }
                    let Some(permit) =
                        crate::scheduler::try_admit_queued_test(runtime.scheduler(), class)
                    else {
                        continue;
                    };
                    let Some(slot) = try_test_slot(handle, is_cargo) else {
                        continue;
                    };
                    let Some(waiting) = queue.take_waiting(&key) else {
                        continue;
                    };
                    super::log_wait(handle.repo_id(), "test_lane_queue", waiting.queued_at);
                    let args = waiting.args;
                    running.fetch_add(1, Ordering::AcqRel);
                    let (running, signal, failed_key) = (&running, &signal, key.clone());
                    let spawned = std::thread::Builder::new()
                        .name("sace-test-run".into())
                        .spawn_scoped(scope, move || {
                            let _reservation = reservation;
                            let _permit = permit;
                            let _ = run(handle, queue, &args, &key, slot);
                            running.fetch_sub(1, Ordering::AcqRel);
                            signal.notify();
                        });
                    if spawned.is_err() {
                        running.fetch_sub(1, Ordering::AcqRel);
                        queue.update(&failed_key, Status::Expired, None);
                    }
                }
                signal.wait_past(seen, queue.idle_timeout());
            }
        });
    }

    /// Hand `waiting` to the FIFO, starting a dispatcher when none is alive.
    fn enqueue(handle: &Arc<crate::registry::RepoHandle>, waiting: Waiting) -> Result<(), JobKey> {
        let queue = handle.test_queue();
        let key = waiting.key.clone();
        match queue.enqueue(waiting) {
            None => return Err(key),
            Some(false) => {}
            Some(true) => {
                let retained = Arc::clone(handle);
                let spawned = std::thread::Builder::new()
                    .name("sace-test-queue".into())
                    .spawn(move || dispatch(&retained));
                if spawned.is_err() {
                    queue.lock().dispatching = false;
                    queue.take_waiting(&key);
                    return Err(key);
                }
            }
        }
        // Wake a sleeping dispatcher: the new job may fit capacity that is already free.
        handle.mcp().scheduler().capacity_signal().notify();
        Ok(())
    }

    fn run(
        handle: &crate::registry::RepoHandle,
        queue: &Queue,
        args: &Value,
        key: &JobKey,
        slot: super::WarmTestSlot<'_>,
    ) -> sace_mcp::ToolResponse {
        let runtime = handle.mcp();
        if !queue.start(key) {
            return sace_mcp::ToolResponse {
                ok: false,
                warnings: sace_engine::WarningDelivery::default(),
                result: json!({
                    "code":"test_stale", "job_id":key.id, "tx_id":key.tx_id, "tx_alive":true,
                    "error":"This test job no longer covers the staged transaction."
                }),
            };
        }
        // This worker may start after a short lease expired. Check it before locking
        // the runtime or store to prepare the command.
        if let Err(refused) = handle.lease_check(&Value::Null, key.tx_id) {
            let code = if refused["error"]["code"].as_i64() == Some(super::rpc_code::LEASE_EXPIRED)
            {
                "lease_expired"
            } else {
                "test_gate_failed"
            };
            let result = json!({
                "code": code,
                "job_id": key.id,
                "tx_id": key.tx_id,
                "error": refused["error"]["message"].as_str().unwrap_or("Could not verify the test transaction lease."),
            });
            queue.update(key, Status::Expired, Some(result.clone()));
            return sace_mcp::ToolResponse {
                ok: false,
                warnings: sace_engine::WarningDelivery::default(),
                result,
            };
        }
        let pending = {
            let mut inner = runtime.lock();
            let mut store = runtime.store_lock();
            let tx = inner.server.commit_engine().active_tx(key.tx_id);
            if !queue.is_current(key)
                || inner.committing.contains(&key.tx_id)
                || inner.mutating.contains(&key.tx_id)
                || tx.is_none_or(|tx| {
                    sace_model::content_hash(tx) != key.revision
                        || store.get_ref(&tx.target_ref).ok().as_ref() != Some(&tx.base_commit)
                })
            {
                queue.update(key, Status::Stale, None);
                return sace_mcp::ToolResponse {
                    ok: false,
                    warnings: sace_engine::WarningDelivery::default(),
                    result: json!({
                        "code":"test_stale", "job_id":key.id, "tx_id":key.tx_id, "tx_alive":true,
                        "error":"The transaction or its branch changed before testing; rebase and re-run the test."
                    }),
                };
            }
            runtime.with_session_cursor(&mut inner.server, &key.owner, |server| {
                server.begin_run_tests(&mut *store, handle.adapter().as_ref(), &key.owner, args)
            })
        };
        let response = super::finish_warm_test(handle, pending, &slot);
        drop(slot);
        let status = if response.ok && response.result["passed"] == true {
            Status::Passed
        } else {
            Status::Failed
        };
        queue.update(key, status, Some(response.result.clone()));
        response
    }

    pub(super) fn schedule(
        handle: &Arc<crate::registry::RepoHandle>,
        session: &str,
        call: &super::ToolCall<'_>,
        tx_id: u64,
    ) -> Value {
        let runtime = handle.mcp();
        let Some(target_reservation) = runtime.reserve_test_target() else {
            return super::tool_reply(
                call.id.clone(),
                false,
                super::no_warnings(),
                json!({ "error": "server is shutting down" }),
            );
        };
        let queue = handle.test_queue();
        let request = sace_model::content_hash(call.args);
        let (key, immediate, class, is_cargo) = {
            // Keep planning, the staged revision, and gate registration on the same
            // transaction view. Pending jobs only retain their arguments and revision.
            let mut inner = runtime.lock();
            if inner.committing.contains(&tx_id) || inner.mutating.contains(&tx_id) {
                return super::tx_busy_error(call.id.clone(), tx_id);
            }
            let Some(tx) = inner.server.commit_engine().active_tx(tx_id) else {
                return super::tool_reply(
                    call.id.clone(),
                    false,
                    super::no_warnings(),
                    json!({"code":"test_stale", "error":"The staged transaction is no longer open."}),
                );
            };
            let revision = sace_model::content_hash(tx);
            let base_snapshot = tx.base_snapshot_id.clone();
            if let Some(job) = queue.existing(tx_id, session, &revision, &request) {
                return super::tool_reply(call.id.clone(), true, super::no_warnings(), job);
            }
            let has_gate = queue.has_gate(tx_id);
            let (pending, immediate, class, is_cargo) = {
                let mut store = runtime.store_lock();
                runtime.with_session_cursor(&mut inner.server, session, |server| {
                    let cursor = server.take_warning_cursor(session);
                    if let Some(cursor) = &cursor {
                        server.put_warning_cursor(session, cursor.clone());
                    }
                    let pending = server.begin_run_tests(
                        &mut *store,
                        handle.adapter().as_ref(),
                        session,
                        call.args,
                    );
                    // Resolved suites use the same Cargo lane and workspace as direct commands.
                    let is_cargo = super::planned_run_is_cargo(&pending);
                    let class = crate::scheduler::run_tests_class(call.args, is_cargo);
                    let immediate =
                        crate::scheduler::try_admit_queued_test(runtime.scheduler(), class)
                            .and_then(|permit| Some((permit, try_test_slot(handle, is_cargo)?)));
                    if (has_gate || immediate.is_none())
                        && let Some(cursor) = cursor
                    {
                        // A queued job plans again after admission. Deliver warnings then.
                        server.put_warning_cursor(session, cursor);
                    }
                    (pending, immediate, class, is_cargo)
                })
            };
            if !has_gate && let Some((_permit, slot)) = immediate {
                drop(inner);
                if let Err(refusal) = handle.lease_check(&call.id, tx_id) {
                    return refusal;
                }
                let response = super::finish_warm_test(handle, pending, &slot);
                return reply(call, response);
            }
            if immediate.is_none() && !queue.has_room() {
                return queue_full(call, tx_id);
            }
            let key = match queue.register(tx_id, session, revision, &base_snapshot, request) {
                Ok(key) => key,
                Err(error) => {
                    return super::tool_reply(
                        call.id.clone(),
                        false,
                        super::no_warnings(),
                        json!({
                            "code":"test_gate_failed", "tx_id":tx_id, "tx_alive":true,
                            "error":format!("Could not record the test gate: {error}")
                        }),
                    );
                }
            };
            (key, immediate, class, is_cargo)
        };
        if let Some((_permit, slot)) = immediate {
            return reply(call, run(handle, queue, call.args, &key, slot));
        }
        drop(target_reservation);
        let job_id = key.id.clone();
        let waiting = Waiting {
            key,
            args: call.args.clone(),
            class,
            is_cargo,
            queued_at: monotonic_now(),
        };
        if let Err(key) = enqueue(handle, waiting) {
            queue.update(&key, Status::Expired, None);
            return queue_full(call, tx_id);
        }
        super::tool_reply(
            call.id.clone(),
            true,
            super::no_warnings(),
            json!({"status":"queued", "job_id":job_id, "tx_id":tx_id}),
        )
    }

    fn reply(call: &super::ToolCall<'_>, response: sace_mcp::ToolResponse) -> Value {
        let warnings =
            serde_json::to_value(&response.warnings).unwrap_or_else(|_| super::no_warnings());
        super::tool_reply(call.id.clone(), response.ok, warnings, response.result)
    }

    fn queue_full(call: &super::ToolCall<'_>, tx_id: u64) -> Value {
        super::tool_reply(
            call.id.clone(),
            false,
            super::no_warnings(),
            json!({
                "code":"test_queue_full", "tx_id":tx_id, "tx_alive":true, "retry_after_ms":1000,
                "error":"The server's pending test queue is full; the staged transaction is retained."
            }),
        )
    }

    pub(super) fn status(
        handle: &crate::registry::RepoHandle,
        session: &str,
        call: &super::ToolCall<'_>,
    ) -> Value {
        let id = call.args["job_id"].as_str().unwrap_or_default();
        let wait_ms = call.args["wait_ms"].as_u64().unwrap_or_default();
        let queue = handle.test_queue();
        match queue.status(session, id, wait_ms) {
            Some(status) => super::tool_reply(call.id.clone(), true, super::no_warnings(), status),
            None => super::tool_reply(
                call.id.clone(),
                false,
                super::no_warnings(),
                json!({
                    "code":"test_job_not_found", "error":"No queued test with that ID belongs to this MCP session."
                }),
            ),
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use std::fs;

        #[test]
        fn cargo_suite_fallback_reserves_a_cargo_slot() {
            let mut args = json!({"suite":"cargo test -p sace-mcp"});
            assert!(!super::super::is_cargo_run(&args));
            args["sgp_cargo_suite_fallback"] = Value::Bool(true);
            assert!(super::super::is_cargo_run(&args));
        }

        #[test]
        fn queued_test_gates_are_owned_revision_bound_and_fail_closed_on_restart()
        -> Result<(), Box<dyn std::error::Error>> {
            let root = std::env::temp_dir().join(format!(
                "sace-queued-test-{}-{}",
                std::process::id(),
                sace_mcp::SystemClock.now_ms()
            ));
            fs::create_dir_all(&root)?;
            let db = root.join("repo.sqlite");
            let queue = Queue::new(Arc::new(SqliteStore::open(&db, 4)?));
            assert_eq!(queue.commit_gate(7, "same", "base"), Ok(None));
            assert!(!queue.has_gate(7));
            let job = queue.register(7, "owner", "same".into(), "base", "request".into())?;
            assert!(
                queue.has_gate(7),
                "the durable gate is written before the ack"
            );
            assert!(queue.status("other", &job.id, 0).is_none());
            assert_eq!(
                queue.status("owner", &job.id, 0).ok_or("missing job")?["status"],
                "queued"
            );
            assert_eq!(
                queue.commit_gate(7, "same", "base").unwrap_err()["code"],
                "test_pending"
            );
            assert_eq!(
                queue
                    .existing(7, "owner", "same", "request")
                    .ok_or("not deduplicated")?["job_id"],
                job.id
            );
            queue.update(&job, Status::Failed, Some(json!({"passed":false})));
            assert_eq!(
                queue.commit_gate(7, "same", "base").unwrap_err()["code"],
                "test_gate_failed"
            );
            queue.update(
                &job,
                Status::Passed,
                Some(json!({"passed":true,"snapshot_id":"tested"})),
            );
            assert_eq!(
                queue.commit_gate(7, "same", "base"),
                Ok(Some(GatePass {
                    job_id: job.id.clone(),
                    tested_snapshot: "base".into(),
                }))
            );
            // Same revision but another base (a rebase without re-testing): fail closed.
            assert_eq!(
                queue.commit_gate(7, "same", "moved").unwrap_err()["code"],
                "test_stale"
            );
            assert_eq!(
                queue.status("owner", &job.id, 0).ok_or("missing result")?["snapshot_id"],
                "tested"
            );
            assert_eq!(
                queue.commit_gate(7, "edited", "base").unwrap_err()["code"],
                "test_stale"
            );
            // A restart (a fresh queue over the same DB) keeps the gate: fail closed.
            let restarted = Queue::new(Arc::new(SqliteStore::open(&db, 4)?));
            assert_eq!(
                restarted.commit_gate(7, "same", "base").unwrap_err()["code"],
                "test_stale"
            );
            queue.close(7);
            assert_eq!(queue.commit_gate(7, "same", "base"), Ok(None));
            assert_eq!(restarted.commit_gate(7, "same", "base"), Ok(None));
            drop((queue, restarted));
            fs::remove_dir_all(root)?;
            Ok(())
        }

        #[test]
        fn queued_expiry_does_not_shorten_a_running_job_or_its_result() {
            let now = monotonic_now();
            let mut job = Job {
                key: JobKey {
                    id: "job".into(),
                    tx_id: 1,
                    revision: "revision".into(),
                    owner: "session".into(),
                    request: "tests".into(),
                    created: now.checked_sub(MAX_PENDING_AGE).unwrap(),
                },
                status: Status::Queued,
                test: None,
                updated: now,
            };
            assert!(job.expired());
            job.status = Status::Running;
            assert!(!job.expired());
            job.status = Status::Passed;
            assert!(!job.expired());
            job.updated = now.checked_sub(MAX_RESULT_AGE).unwrap();
            assert!(job.expired());
        }

        #[cfg(unix)]
        #[test]
        fn hosted_staged_test_waits_for_budget_without_blocking_staging()
        -> Result<(), Box<dyn std::error::Error>> {
            use crate::mcp_http::tool_response;
            use crate::registry::{RegistryConfig, RepoRegistry};
            use crate::scheduler::{COMPILE_WEIGHT_MB, LaneScheduler};
            use sace_engine::SimClock;
            use sace_model::Snapshot;

            let root = std::env::temp_dir().join(format!(
                "sace-queued-hosted-test-{}-{}",
                std::process::id(),
                sace_mcp::SystemClock.now_ms()
            ));
            let mut config = RegistryConfig::new(root.join("data"));
            let lanes = Arc::new(LaneScheduler::new(COMPILE_WEIGHT_MB, 1));
            config.scheduler = Arc::clone(&lanes);
            config.test_slots_per_repo = 1;
            let clock: Arc<dyn Clock> = Arc::new(SimClock::new(1_700_000_000_000));
            let registry = RepoRegistry::open(config, clock)?;
            registry.import_snapshot(
                registry.new_entry("r", None, Vec::new())?,
                "seed",
                Snapshot::default(),
            )?;
            let handle = registry.open_or_get("r")?;
            let call = |session: &str, name: &str, args: Value| -> Result<Value, &'static str> {
                let msg = json!({"jsonrpc":"2.0","id":1,"method":"tools/call",
                    "params":{"name":name,"arguments":args}});
                let response = handle
                    .dispatch_jsonrpc(session, &msg, None, Some(&handle))
                    .ok_or("no reply")?;
                tool_response(&response).ok_or("no tool response")
            };
            let tx_id = call("owner", "begin_tx", json!({"ref":"main"}))?["result"]["tx_id"]
                .as_u64()
                .ok_or("begin_tx returned no tx")?;
            let occupied = lanes
                .try_admit_compile()
                .map_err(|_| "could not fill budget")?;
            let args = json!({"tx_id":tx_id,"queue_on_busy":true,"command":"sh","args":["-c","printf queued-done"]});
            let queued = call("owner", "run_tests", args.clone())?;
            assert_eq!(queued["result"]["status"], "queued", "{queued}");
            let job_id = queued["result"]["job_id"].clone();
            assert_eq!(
                call("owner", "run_tests", args)?["result"]["job_id"],
                job_id
            );
            assert_eq!(
                call("other", "test_status", json!({"job_id":job_id}))?["result"]["code"],
                "test_job_not_found"
            );
            assert_eq!(
                call("owner", "commit", json!({"tx_id":tx_id}))?["result"]["code"],
                "test_pending"
            );
            drop(occupied);
            let complete = call(
                "owner",
                "test_status",
                json!({"job_id":job_id, "wait_ms":10000}),
            )?;
            assert_eq!(complete["result"]["status"], "passed", "{complete}");
            assert_eq!(complete["result"]["test"]["stdout"], "queued-done");
            assert_eq!(call("owner", "abort", json!({"tx_id":tx_id}))?["ok"], true);
            // Memory is available now, but the per-repo Cargo slot is occupied.
            let tx_id = call("owner", "begin_tx", json!({"ref":"main"}))?["result"]["tx_id"]
                .as_u64()
                .ok_or("begin_tx returned no tx for the slot probe")?;
            let slot = handle.mcp().cargo_slots.acquire();
            let queued = call(
                "owner",
                "run_tests",
                json!({
                    "tx_id":tx_id, "queue_on_busy":true, "command":"sh",
                    "args":["-c","command -v cargo >/dev/null; printf slot-done"]
                }),
            )?;
            assert_eq!(queued["result"]["status"], "queued", "{queued}");
            let job_id = queued["result"]["job_id"].clone();
            drop(slot);
            let complete = call(
                "owner",
                "test_status",
                json!({"job_id":job_id, "wait_ms":10000}),
            )?;
            assert_eq!(complete["result"]["status"], "passed", "{complete}");
            assert_eq!(complete["result"]["test"]["stdout"], "slot-done");
            assert_eq!(call("owner", "abort", json!({"tx_id":tx_id}))?["ok"], true);
            drop(handle);
            drop(registry);
            fs::remove_dir_all(root)?;
            Ok(())
        }
    }
}

fn authenticated_tool_reply(reply: Value) -> Value {
    let Some(response) = tool_response(&reply) else {
        return reply;
    };
    let result = &response["result"];
    let mut denied = result;
    while let Some(nested) = denied.get("op_error") {
        denied = nested;
    }
    let Some(mut details) = denied["policy_violation"].as_object().cloned() else {
        return reply;
    };
    for key in ["tx_id", "tx_alive", "op_index"] {
        if let Some(value) = result.get(key) {
            details.insert(key.to_owned(), value.clone());
        }
    }
    let message = denied["error"].as_str().unwrap_or("write denied by policy");
    let mut refusal = rpc_error(reply["id"].clone(), rpc_code::POLICY_DENIED, message);
    refusal["error"]["data"] = Value::Object(details);
    refusal
}

fn warm_test_slot<'a>(
    root: Option<&std::path::Path>,
    repo_id: &str,
    is_cargo: bool,
    lease: TestSlot<'a>,
) -> WarmTestSlot<'a> {
    let index = lease.index();
    let state = lease.pool.warm_state(index);
    let workspace_owner = format!("{repo_id}-pool-{}", lease.pool.workspace_id());
    WarmTestSlot {
        _lease: lease,
        workspace: slot_workspace_dir(root, &workspace_owner, index),
        state,
        cargo_target: is_cargo.then(|| slot_target_dir(root, index)),
    }
}

fn finish_warm_test(
    handle: &RepoHandle,
    pending: RunTestsCall,
    slot: &WarmTestSlot<'_>,
) -> ToolResponse {
    let pending = pending.with_warm_workspace_slot(&slot.workspace, &slot.state);
    let pending = match &slot.cargo_target {
        Some(dir) => pending.with_cargo_target_dir(dir),
        None => pending,
    };
    // Per-job memory caps (issue #101) unless the server's own environment overrides them.
    let pending = crate::scheduler::default_child_env(|key| std::env::var_os(key).is_some())
        .into_iter()
        .fold(pending, |run, (key, value)| {
            run.with_default_env(key, value)
        });
    pending.finish(handle.adapter().as_ref())
}
