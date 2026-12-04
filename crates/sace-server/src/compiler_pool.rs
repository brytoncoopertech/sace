//! Bounded pool of warm compiler workers for lock-free parallel Phase 1 + 1 ms Phase 2 CAS.

use axum::response::{IntoResponse, Response};
use http::{StatusCode, header};
use sace_engine::commit::{
    CheckedDeltaTx, CheckedTx, Phase2DeltaOutcome, Phase2Outcome, load_check_slice_delta,
    load_reanalysis_slice_delta, phase1_check_delta_on_slice, phase2_cas, phase2_cas_delta,
    reanalyze_tx,
};
use sace_engine::{
    CommitEngine, CommitError, CommitMeta, CommitPins, LanguageAdapter, ObjectStore, ParsedSymbol,
    StoreError, TxHandle,
};
use sace_model::{
    Commit, CommitId, ContainerId, Contract, DependencyEdge, Diagnostic, ProjectedContainer,
    Snapshot, SymbolId, SymbolVersion,
};
use std::collections::BTreeSet;
use std::fmt;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, PoisonError};
use std::time::{Duration, Instant};
use tokio::sync::{OwnedSemaphorePermit, Semaphore, TryAcquireError};

/// Configuration for a per-repo parallel compiler worker pool.
#[derive(Debug, Clone)]
pub struct CompilerPoolConfig {
    /// Warm `LanguageAdapter` worker slots (clamped to `>= 1`): at most this many compiler jobs
    /// (Phase 1 validations, analyses, projections) run at once per repo.
    pub max_workers: usize,
    /// Requests allowed to WAIT for a busy worker; one more fails fast with
    /// [`CompilerPoolError::Overloaded`] (HTTP `429 Too Many Requests`).
    pub max_queue_depth: usize,
    /// `Retry-After` hint (seconds) carried by [`CompilerPoolError::Overloaded`].
    pub retry_after_secs: u64,
}

impl Default for CompilerPoolConfig {
    fn default() -> Self {
        Self {
            max_workers: 4,
            max_queue_depth: 256,
            retry_after_secs: 1,
        }
    }
}

/// Bounded pool of `N` warm [`LanguageAdapter`] worker slots for lock-free parallel Phase 1.
///
/// A [`tokio::sync::Semaphore`] bounds concurrent compiler jobs to `max_workers`; a queue
/// counter bounds waiters to `max_queue_depth` (beyond it: [`CompilerPoolError::Overloaded`]).
/// Every job runs on `tokio::task::spawn_blocking`, so async HTTP handlers never block a Tokio
/// worker thread on `tsgo` / `rustc` / Python.
#[derive(Clone)]
pub struct CompilerPool {
    shared: Arc<PoolShared>,
    repo: Option<Arc<str>>,
}

impl CompilerPool {
    /// Build a pool whose slot `i` runs on `make_worker(i)` (e.g. one warm adapter process per
    /// slot). `config.max_workers` is clamped to at least 1.
    pub fn new(
        mut config: CompilerPoolConfig,
        make_worker: impl FnMut(usize) -> Arc<dyn LanguageAdapter>,
    ) -> Self {
        config.max_workers = config.max_workers.max(1);
        let n = config.max_workers;
        let workers: Vec<Arc<dyn LanguageAdapter>> = (0..n).map(make_worker).collect();
        Self {
            shared: Arc::new(PoolShared {
                config,
                workers,
                free_slots: Mutex::new((0..n).rev().collect()),
                permits: Arc::new(Semaphore::new(n)),
                queued: AtomicUsize::new(0),
                outside_workers: ValidationActivity::default(),
            }),
            repo: None,
        }
    }

    pub(crate) fn with_repo(mut self, repo: &str) -> Self {
        self.repo = Some(Arc::from(repo));
        self
    }

    fn log_wait(&self, resource: &'static str, started: Instant) {
        if let Some(repo) = &self.repo {
            crate::request_log::log_wait(repo, resource, started);
        }
    }

    /// Pool whose every slot shares one (thread-safe) adapter.
    pub fn with_shared_adapter(
        config: CompilerPoolConfig,
        adapter: &Arc<dyn LanguageAdapter>,
    ) -> Self {
        Self::new(config, |_| Arc::clone(adapter))
    }

    pub fn max_workers(&self) -> usize {
        self.shared.config.max_workers
    }

    pub fn max_queue_depth(&self) -> usize {
        self.shared.config.max_queue_depth
    }

    /// Requests currently waiting for a worker.
    pub fn queued(&self) -> usize {
        self.shared.queued.load(Ordering::Acquire)
    }

    /// Worker slots not leased right now.
    pub fn idle_workers(&self) -> usize {
        self.shared.permits.available_permits()
    }

    /// Leased pool workers plus validation running on this repo's dedicated adapters.
    pub fn active_workers(&self) -> usize {
        self.max_workers()
            .saturating_sub(self.idle_workers())
            .saturating_add(self.shared.outside_workers.0.load(Ordering::Relaxed))
    }

    pub(crate) fn validation_activity(&self) -> ValidationActivity {
        self.shared.outside_workers.clone()
    }

    /// Run `job` on one leased worker adapter ON THE CALLING THREAD, for a caller already on a
    /// blocking thread (the MCP backend runs inside `spawn_blocking`): the lease is taken with
    /// `runtime.block_on` under the same backpressure as a commit's Phase 1 (at most
    /// `max_workers` jobs at once; beyond `max_queue_depth` waiters the call fails fast with
    /// [`CompilerPoolError::Overloaded`]) and released when `job` returns. The caller must hold
    /// no repo lock: a job may wait for a worker and then run a slow compiler call.
    ///
    /// Must NOT be called from an async task (`block_on` would panic).
    pub fn with_worker_blocking<T>(
        &self,
        runtime: &tokio::runtime::Handle,
        job: impl FnOnce(&dyn LanguageAdapter) -> T,
    ) -> Result<T, CompilerPoolError> {
        let mut lease = runtime.block_on(self.acquire())?;
        lease.run_inline(job)
    }

    /// `preview_tx` (dry-run commit report of an open tx copy `tx`) on one pooled worker over
    /// `store` (the repo's pooled read-only connections): see [`Self::with_worker_blocking`].
    pub fn run_preview_blocking(
        &self,
        runtime: &tokio::runtime::Handle,
        store: &dyn ObjectStore,
        tx: &TxHandle,
    ) -> Result<serde_json::Value, CompilerPoolError> {
        self.with_worker_blocking(runtime, |adapter| {
            sace_mcp::tx_preview::preview_tx_report(store, adapter, tx)
        })
    }

    /// Shut the pool down: pending and future `acquire` calls fail with `Closed`.
    pub fn close(&self) {
        self.shared.permits.close();
    }

    /// Lease a warm worker slot, waiting while all are busy, unless `max_queue_depth` requests
    /// already wait (then fail fast with [`CompilerPoolError::Overloaded`]).
    pub async fn acquire(&self) -> Result<WorkerLease, CompilerPoolError> {
        let shared = &self.shared;
        let permit = match Arc::clone(&shared.permits).try_acquire_owned() {
            Ok(permit) => permit,
            Err(TryAcquireError::Closed) => return Err(CompilerPoolError::Closed),
            Err(TryAcquireError::NoPermits) => {
                let Some(_ticket) =
                    QueueTicket::enter(&shared.queued, shared.config.max_queue_depth)
                else {
                    return Err(CompilerPoolError::Overloaded {
                        retry_after_secs: shared.config.retry_after_secs,
                    });
                };
                let started = crate::request_log::now();
                let permit = Arc::clone(&shared.permits).acquire_owned().await;
                self.log_wait("compiler_worker", started);
                permit.map_err(|_| CompilerPoolError::Closed)?
            }
        };
        let index = shared
            .free_slots
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .pop()
            .ok_or_else(|| CompilerPoolError::WorkerFailed("no free worker slot".into()))?;
        let Some(adapter) = shared.workers.get(index).cloned() else {
            return Err(CompilerPoolError::WorkerFailed(format!(
                "worker slot {index} out of range"
            )));
        };
        Ok(WorkerLease {
            slot: Some(WorkerSlot {
                shared: Arc::clone(shared),
                index,
                adapter,
                _permit: permit,
            }),
        })
    }
}

/// Errors of the compiler pool and the two-phase commit orchestrator.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum CompilerPoolError {
    /// Every worker is busy and `max_queue_depth` requests are already waiting.
    #[error("compiler pool overloaded: retry after {retry_after_secs}s")]
    Overloaded { retry_after_secs: u64 },
    /// The pool was shut down ([`CompilerPool::close`]).
    #[error("compiler pool is shut down")]
    Closed,
    /// A compiler job panicked or its worker slot was lost.
    #[error("compiler worker failed: {0}")]
    WorkerFailed(String),
    /// The repository store mutex was poisoned by a panicking holder.
    #[error("repository store lock poisoned")]
    StorePoisoned,
    /// Storage failure while reading `HEAD` / snapshots or landing a commit.
    #[error(transparent)]
    Commit(#[from] CommitError),
}

impl CompilerPoolError {
    /// HTTP status for this error (`Overloaded` -> `429 Too Many Requests`).
    pub fn status_code(&self) -> StatusCode {
        match self {
            Self::Overloaded { .. } => StatusCode::TOO_MANY_REQUESTS,
            Self::Closed => StatusCode::SERVICE_UNAVAILABLE,
            Self::WorkerFailed(_) | Self::StorePoisoned | Self::Commit(CommitError::Store(_)) => {
                StatusCode::INTERNAL_SERVER_ERROR
            }
            Self::Commit(CommitError::ValidationFailed(_)) => StatusCode::UNPROCESSABLE_ENTITY,
            Self::Commit(
                CommitError::WriteConflict(_)
                | CommitError::ContainerConflict(_)
                | CommitError::ScopeCollision { .. }
                | CommitError::RetriesExhausted { .. },
            ) => StatusCode::CONFLICT,
            Self::Commit(CommitError::TxNotFound(_)) => StatusCode::NOT_FOUND,
            Self::Commit(_) => StatusCode::BAD_REQUEST,
        }
    }
}

impl IntoResponse for CompilerPoolError {
    fn into_response(self) -> Response {
        let status = self.status_code();
        let body = axum::Json(serde_json::json!({ "ok": false, "error": self.to_string() }));
        match self {
            Self::Overloaded { retry_after_secs } => (
                status,
                [(header::RETRY_AFTER, retry_after_secs.to_string())],
                body,
            )
                .into_response(),
            _ => (status, body).into_response(),
        }
    }
}

/// State shared by a [`CompilerPool`] and every outstanding [`WorkerLease`].
struct PoolShared {
    config: CompilerPoolConfig,
    workers: Vec<Arc<dyn LanguageAdapter>>,
    free_slots: Mutex<Vec<usize>>,
    permits: Arc<Semaphore>,
    queued: AtomicUsize,
    outside_workers: ValidationActivity,
}

#[derive(Clone, Default)]
pub(crate) struct ValidationActivity(Arc<AtomicUsize>);

impl ValidationActivity {
    pub(crate) fn enter(&self) -> ValidationGuard<'_> {
        self.0.fetch_add(1, Ordering::Relaxed);
        ValidationGuard(&self.0)
    }
}

pub(crate) struct ValidationGuard<'a>(&'a AtomicUsize);

impl Drop for ValidationGuard<'_> {
    fn drop(&mut self) {
        self.0.fetch_sub(1, Ordering::Relaxed);
    }
}

impl fmt::Debug for CompilerPool {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CompilerPool")
            .field("config", &self.shared.config)
            .field("idle_workers", &self.idle_workers())
            .field("queued", &self.queued())
            .finish_non_exhaustive()
    }
}

/// RAII count of one request waiting for a worker (released on drop, including cancellation).
struct QueueTicket<'a>(&'a AtomicUsize);

impl<'a> QueueTicket<'a> {
    fn enter(queued: &'a AtomicUsize, max_queue_depth: usize) -> Option<Self> {
        queued
            .fetch_update(Ordering::AcqRel, Ordering::Acquire, |q| {
                (q < max_queue_depth).then_some(q + 1)
            })
            .ok()
            .map(|_| Self(queued))
    }
}

impl Drop for QueueTicket<'_> {
    fn drop(&mut self) {
        self.0.fetch_sub(1, Ordering::AcqRel);
    }
}

/// One leased worker slot; returns itself to the free list on drop, BEFORE its permit is
/// released (field drop order), so a permit holder always finds a free slot.
struct WorkerSlot {
    shared: Arc<PoolShared>,
    index: usize,
    adapter: Arc<dyn LanguageAdapter>,
    _permit: OwnedSemaphorePermit,
}

impl Drop for WorkerSlot {
    fn drop(&mut self) {
        self.shared
            .free_slots
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .push(self.index);
    }
}

/// Exclusive lease of one warm compiler worker (see [`CompilerPool::acquire`]).
///
/// While a job runs, the slot travels INTO the blocking task: if the awaiting future is
/// cancelled, the slot is only freed once the job really finishes, so the pool never runs more
/// than `max_workers` compiler jobs at once.
pub struct WorkerLease {
    slot: Option<WorkerSlot>,
}

impl fmt::Debug for WorkerLease {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("WorkerLease")
            .field("slot", &self.slot())
            .finish()
    }
}

impl WorkerLease {
    /// Index of the leased worker slot (`None` after a cancelled job took it).
    pub fn slot(&self) -> Option<usize> {
        self.slot.as_ref().map(|s| s.index)
    }

    /// Run `job` on this worker's adapter via `tokio::task::spawn_blocking`.
    pub async fn run<T, F>(&mut self, job: F) -> Result<T, CompilerPoolError>
    where
        F: FnOnce(&dyn LanguageAdapter) -> T + Send + 'static,
        T: Send + 'static,
    {
        let slot = self.slot.take().ok_or_else(|| {
            CompilerPoolError::WorkerFailed("worker lease lost its slot to a cancelled job".into())
        })?;
        let (slot, out) = tokio::task::spawn_blocking(move || {
            let out = job(slot.adapter.as_ref());
            (slot, out)
        })
        .await
        .map_err(|e| CompilerPoolError::WorkerFailed(e.to_string()))?;
        self.slot = Some(slot);
        Ok(out)
    }

    /// Run `job` on this worker's adapter ON THE CALLING THREAD. Only for callers that already
    /// sit on a blocking thread (e.g. inside `spawn_blocking`): it never consumes a second
    /// blocking-pool thread, so 1,000+ concurrent commits cannot starve the pool on nested
    /// `spawn_blocking` jobs.
    pub fn run_inline<T>(
        &mut self,
        job: impl FnOnce(&dyn LanguageAdapter) -> T,
    ) -> Result<T, CompilerPoolError> {
        let slot = self.slot.as_ref().ok_or_else(|| {
            CompilerPoolError::WorkerFailed("worker lease lost its slot to a cancelled job".into())
        })?;
        Ok(job(slot.adapter.as_ref()))
    }

    /// [`Self::run`] (`inline = false`) or [`Self::run_inline`] (`inline = true`).
    async fn run_mode<T, F>(&mut self, inline: bool, job: F) -> Result<T, CompilerPoolError>
    where
        F: FnOnce(&dyn LanguageAdapter) -> T + Send + 'static,
        T: Send + 'static,
    {
        if inline {
            self.run_inline(job)
        } else {
            self.run(job).await
        }
    }

    /// [`LanguageAdapter::analyze_symbol`] off the async runtime.
    pub async fn analyze_symbol(
        &mut self,
        overlay: Arc<Snapshot>,
        symbol: SymbolVersion,
    ) -> Result<Result<(BTreeSet<DependencyEdge>, Contract), String>, CompilerPoolError> {
        self.run(move |a| a.analyze_symbol(&overlay, &symbol)).await
    }

    /// [`LanguageAdapter::parse_symbol_in_language`] off the async runtime.
    pub async fn parse_symbol_in_language(
        &mut self,
        language: String,
        body: String,
    ) -> Result<Result<ParsedSymbol, String>, CompilerPoolError> {
        self.run(move |a| a.parse_symbol_in_language(&language, &body))
            .await
    }

    /// [`LanguageAdapter::validate_scoped`] off the async runtime.
    pub async fn validate_scoped(
        &mut self,
        overlay: Arc<Snapshot>,
        to_check: BTreeSet<SymbolId>,
    ) -> Result<Result<(), Vec<Diagnostic>>, CompilerPoolError> {
        self.run(move |a| a.validate_scoped(&overlay, &to_check))
            .await
    }

    /// [`LanguageAdapter::project_container`] off the async runtime.
    pub async fn project_container(
        &mut self,
        snapshot: Arc<Snapshot>,
        container_id: ContainerId,
    ) -> Result<Result<ProjectedContainer, String>, CompilerPoolError> {
        self.run(move |a| a.project_container(&snapshot, &container_id))
            .await
    }

    /// [`LanguageAdapter::rename_symbol_body`] off the async runtime.
    pub async fn rename_symbol_body(
        &mut self,
        language: String,
        body: String,
        old_name: String,
        new_name: String,
        is_definition: bool,
    ) -> Result<Result<(String, usize), String>, CompilerPoolError> {
        self.run(move |a| {
            a.rename_symbol_body(&language, &body, &old_name, &new_name, is_definition)
        })
        .await
    }
}

/// Phase 2 retries after a transient `SQLITE_BUSY` before the store error is reported.
const MAX_TRANSIENT_STORE_RETRIES: u32 = 8;

/// `true` for lock-contention errors of a WAL `SQLite` store that a retry resolves.
fn is_transient_store_error(e: &StoreError) -> bool {
    let message = e.to_string().to_ascii_lowercase();
    message.contains("database is locked")
        || message.contains("database table is locked")
        || message.contains("database is busy")
}

/// One repository's object store, shared by readers and the Phase 2 committer. Held only for
/// short synchronous store calls, never across an `.await` or a compiler job.
pub type SharedStore = Arc<Mutex<dyn ObjectStore>>;

/// How [`RepoCommitter::two_phase_commit`] landed a transaction.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Phase2Path {
    /// `HEAD` was still `tx.base`: landed without re-running the compiler.
    FastForward,
    /// `HEAD` moved orthogonally (no written symbol, dependency target, impacted caller or
    /// touched container changed): the staged delta was applied onto `HEAD` directly.
    Orthogonal,
    /// `HEAD` overlapped; Phase 1 was re-run against `HEAD` outside the lock and passed.
    Revalidated,
}

/// Explicit conditions a two-phase commit must still satisfy at its Phase 2 CAS, checked under
/// the commit lock against the head it would land on (Model `test_gate.qnt`).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct CommitPreconditions {
    /// A queued test passed on exactly this snapshot (the tx's base): the commit may only land
    /// on it, i.e. while the branch head is still that snapshot. Never auto-rebased past.
    pub required_tested_snapshot: Option<String>,
    /// GC pins the committing tx owns and the landed commit releases atomically (the engine
    /// tx's pin, #284): a refused commit keeps them.
    pub release_pins: Vec<String>,
    /// GC pins the committing tx owns that the host releases right after landing (its durable
    /// lease row's pin): never released by the commit, never worth a pinned read index.
    pub exclude_pins: Vec<String>,
}

/// Why [`CommitPreconditions`] refused a commit; nothing was written and the tx stays open.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PreconditionFailed {
    /// The branch moved after the passing test: landing would ship an untested merge.
    TestedSnapshotMoved {
        tested_snapshot: String,
        head_snapshot: String,
        head_commit: CommitId,
    },
}

impl CommitPreconditions {
    /// `Err` when `head_snapshot` (at `head_commit`) is not the snapshot these preconditions
    /// require the commit to land on.
    pub fn check(
        &self,
        head_commit: &CommitId,
        head_snapshot: &str,
    ) -> Result<(), PreconditionFailed> {
        match &self.required_tested_snapshot {
            Some(tested) if tested != head_snapshot => {
                Err(PreconditionFailed::TestedSnapshotMoved {
                    tested_snapshot: tested.clone(),
                    head_snapshot: head_snapshot.to_owned(),
                    head_commit: head_commit.clone(),
                })
            }
            _ => Ok(()),
        }
    }
}

/// Result of [`RepoCommitter::two_phase_commit`]. The caller's transaction stays open on every
/// outcome but `Committed` (where its owner closes it and releases its GC pin).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CommitOutcome {
    Committed {
        commit: Commit,
        path: Phase2Path,
        /// Phase 1 validations run (1 + auto-rebases).
        phase1_runs: u32,
    },
    /// `HEAD` overlaps this tx beyond what auto-rebase may resolve: `rebase_tx` and retry.
    NeedsRebase {
        head_commit: CommitId,
        conflicting_symbols: Vec<SymbolId>,
        conflicting_containers: Vec<ContainerId>,
        reason: String,
    },
    /// The tx is invalid (on its base or after an auto-rebase onto `HEAD`).
    Rejected(CommitError),
    /// A one-shot edit's client observations changed before the commit's writer boundary.
    ReadConflict(sace_mcp::apply_edits::ApplyConflict),
    /// The merged post-commit `sace.toml` (#142) is invalid or names a path the result lacks,
    /// checked under the writer lock against the head the commit would land on. Nothing was
    /// written; the tx stays open.
    ConfigRefused(Vec<sace_mcp::repo_config::ConfigIssue>),
    /// The caller's [`CommitPreconditions`] do not hold at the head the commit would land on
    /// (checked under the commit lock). Nothing was written; the tx stays open.
    PreconditionFailed(PreconditionFailed),
    /// The base snapshot of a FULL-snapshot store exceeds [`RepoCommitter::with_max_symbols`]:
    /// nothing was validated or written; commit through the engine instead. Never returned by a
    /// delta store (`SqliteStore`), whose two-phase commit is `O(k)`.
    TooLarge { symbols: usize, max_symbols: usize },
}

/// What one Phase 1 run of [`RepoCommitter::two_phase_commit`] validates against.
enum CheckTarget {
    /// Full-snapshot store (`MemoryStore`): the whole snapshot.
    Full(Arc<Snapshot>),
    /// Delta store (`SqliteStore`): only the snapshot id; Phase 1 cuts its `O(k)` closure slice.
    Delta(String),
}

/// A passed Phase 1 run, matching its [`CheckTarget`].
enum Checked {
    Full(CheckedTx),
    Delta(Box<CheckedDeltaTx>),
}

/// Phase 2 outcome of either store kind ([`Phase2Outcome`] / [`Phase2DeltaOutcome`]).
enum Landing {
    ReadConflict(sace_mcp::apply_edits::ApplyConflict),
    ConfigRefused(Vec<sace_mcp::repo_config::ConfigIssue>),
    PreconditionFailed(PreconditionFailed),
    Landed {
        commit: Commit,
        fast_forward: bool,
    },
    /// Re-run Phase 1 against `next` (`HEAD`).
    Stale {
        head_commit: CommitId,
        next: CheckTarget,
    },
}

/// Per-repo 2-phase concurrent commit orchestrator.
///
/// - Phase 1 (parallel, lock-free on the DB): lease a compiler worker, re-extract staged bodies
///   and run scoped validation over `base + staged` — holding NO store or commit lock. On a
///   delta store (`SqliteStore`) [`load_reanalysis_slice_delta`] and [`load_check_slice_delta`]
///   cut `O(k)` closure slices. The MCP runtime uses independent WAL read snapshots for these
///   reads, leaving its writer available to other transactions. No full snapshot is
///   loaded for a tx on a ref with a synced `HEAD` index (e.g. `main`), whatever the repo size.
/// - Phase 2 (serialized by `commit_lock`, ~1 ms, compiler-free): [`phase2_cas_delta`] (an
///   `O(k)` delta commit; [`phase2_cas`] on a full-snapshot store) against the latest `HEAD`. Fast-forward when `HEAD == base`; orthogonal `HEAD` moves land directly;
///   overlapping moves release the lock and re-run Phase 1 on `HEAD` (up to
///   `max_auto_rebases`), then [`CommitOutcome::NeedsRebase`] — or, with
///   [`RepoCommitter::with_locked_fallback`], one final pessimistic attempt that holds the commit
///   lock across Phase 1 + Phase 2 so `HEAD` cannot move under it (guaranteed progress for
///   orthogonal work under heavy contention).
pub struct RepoCommitter {
    store: SharedStore,
    /// Shared with this repo's [`crate::group_commit::GroupCommitter`] (see
    /// [`Self::group_committer`]): only one of them moves a ref at a time.
    commit_lock: Arc<tokio::sync::Mutex<()>>,
    pool: CompilerPool,
    guard_adapter: Arc<dyn LanguageAdapter>,
    max_auto_rebases: u32,
    locked_fallback: bool,
    max_symbols: Option<usize>,
    transient_retries: std::sync::atomic::AtomicU64,
}

impl fmt::Debug for RepoCommitter {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RepoCommitter")
            .field("pool", &self.pool)
            .field("max_auto_rebases", &self.max_auto_rebases)
            .finish_non_exhaustive()
    }
}

impl RepoCommitter {
    async fn lock_commit(&self) -> tokio::sync::MutexGuard<'_, ()> {
        let started = crate::request_log::now();
        let guard = self.commit_lock.lock().await;
        self.pool.log_wait("repo_commit_lock", started);
        guard
    }
    /// Auto-rebase + Phase 1 re-runs before [`CommitOutcome::NeedsRebase`].
    pub const DEFAULT_MAX_AUTO_REBASES: u32 = 2;

    /// `guard_adapter` answers Phase 2's cheap `impacted` queries; give it its own adapter
    /// instance so Phase 2 never waits behind a Phase 1 compile on a pooled worker.
    pub fn new(
        store: SharedStore,
        pool: CompilerPool,
        guard_adapter: Arc<dyn LanguageAdapter>,
    ) -> Self {
        Self {
            store,
            commit_lock: Arc::new(tokio::sync::Mutex::new(())),
            pool,
            guard_adapter,
            max_auto_rebases: Self::DEFAULT_MAX_AUTO_REBASES,
            locked_fallback: false,
            max_symbols: None,
            transient_retries: std::sync::atomic::AtomicU64::new(0),
        }
    }

    /// On a FULL-snapshot store only (`MemoryStore`), decline ([`CommitOutcome::TooLarge`]) txs
    /// whose base snapshot holds more than `max_symbols` symbols: there Phase 1 / Phase 2 cost
    /// O(n) per commit. Ignored on a delta store (`SqliteStore`), where every phase is O(k).
    pub fn with_max_symbols(mut self, max_symbols: Option<usize>) -> Self {
        self.max_symbols = max_symbols;
        self
    }

    /// Phase 2 attempts retried after a transient `SQLITE_BUSY` (lifetime total).
    pub fn transient_store_retries(&self) -> u64 {
        self.transient_retries.load(Ordering::Relaxed)
    }

    pub fn with_max_auto_rebases(mut self, max_auto_rebases: u32) -> Self {
        self.max_auto_rebases = max_auto_rebases;
        self
    }

    /// After `max_auto_rebases` optimistic re-runs, make ONE last attempt with Phase 1 + Phase 2
    /// both under the commit lock (instead of [`CommitOutcome::NeedsRebase`]). Optimistic
    /// Phase 1 can starve when `HEAD` keeps moving faster than a busy pool validates; the locked
    /// attempt always sees a `HEAD` no other committer of this repo can move.
    pub fn with_locked_fallback(mut self, enabled: bool) -> Self {
        self.locked_fallback = enabled;
        self
    }

    pub fn pool(&self) -> &CompilerPool {
        &self.pool
    }

    pub fn store(&self) -> &SharedStore {
        &self.store
    }

    /// A pre-commit bisecting group committer for this repo (`models/group_commit_bisect.qnt`):
    /// same store, validates on the same compiler pool, and shares this committer's commit lock
    /// so group batches and two-phase commits never move a ref concurrently.
    pub fn group_committer(
        &self,
        config: crate::group_commit::GroupCommitConfig,
    ) -> crate::group_commit::GroupCommitter {
        crate::group_commit::GroupCommitter::with_parts(
            Arc::clone(&self.store),
            Arc::clone(&self.guard_adapter),
            Some(self.pool.clone()),
            Arc::clone(&self.commit_lock),
            config,
        )
    }

    /// Run one short synchronous store call under the store mutex.
    fn with_store<T>(
        &self,
        f: impl FnOnce(&mut dyn ObjectStore) -> T,
    ) -> Result<T, CompilerPoolError> {
        let started = crate::request_log::now();
        let mut guard = self
            .store
            .lock()
            .map_err(|_| CompilerPoolError::StorePoisoned)?;
        self.pool.log_wait("repo_store_lock", started);
        Ok(f(&mut *guard))
    }

    fn head_of(&self, tx: &TxHandle) -> Result<CommitId, CompilerPoolError> {
        Ok(self
            .with_store(|s| s.get_ref(&tx.target_ref))?
            .map_err(CommitError::from)?)
    }

    /// Snapshot at `tx.target_ref`'s current `HEAD`.
    fn head_snapshot_of(&self, tx: &TxHandle) -> Result<Snapshot, CompilerPoolError> {
        Ok(self
            .with_store(|s| {
                let head = s.get_ref(&tx.target_ref)?;
                let commit = s.get_commit(&head)?;
                s.get_snapshot(&commit.snapshot_id)
            })?
            .map_err(CommitError::from)?)
    }

    /// Commit `tx` with the 2-phase concurrent protocol (see [`RepoCommitter`]). `tx` itself is
    /// never consumed: on anything but `Committed` it stays open for `rebase_tx` / retry.
    pub async fn two_phase_commit(
        &self,
        tx: &TxHandle,
        meta: &CommitMeta,
    ) -> Result<CommitOutcome, CompilerPoolError> {
        self.two_phase_commit_mode(tx, meta, false, None, None, &CommitPreconditions::default())
            .await
    }

    /// [`Self::two_phase_commit`] for a caller already on a blocking thread (the MCP backend
    /// runs inside `spawn_blocking`): drives the protocol with `runtime.block_on` and runs each
    /// Phase 1 job inline on the calling thread (still bounded by the pool's worker permits and
    /// `max_queue_depth`), and takes the commit lock without an executor hop.
    ///
    /// Must NOT be called from an async task (`block_on` would panic).
    pub fn two_phase_commit_blocking(
        &self,
        runtime: &tokio::runtime::Handle,
        tx: &TxHandle,
        meta: &CommitMeta,
    ) -> Result<CommitOutcome, CompilerPoolError> {
        runtime.block_on(self.two_phase_commit_mode(
            tx,
            meta,
            true,
            None,
            None,
            &CommitPreconditions::default(),
        ))
    }

    /// Evaluate the authenticated caller's policy and `preconditions` under the Phase 2 writer
    /// lock.
    pub(crate) fn two_phase_commit_scoped(
        &self,
        runtime: &tokio::runtime::Handle,
        tx: &TxHandle,
        meta: &CommitMeta,
        reads: Option<&sace_mcp::apply_edits::ApplyReadSet>,
        policy: (
            &sace_model::policy::CallerPolicyScope,
            &crate::registry::RepoEntry,
        ),
        preconditions: &CommitPreconditions,
    ) -> Result<CommitOutcome, CompilerPoolError> {
        runtime.block_on(self.two_phase_commit_mode(
            tx,
            meta,
            true,
            reads,
            Some(policy),
            preconditions,
        ))
    }

    /// What a locked re-validation checks against: `HEAD`'s snapshot id on a delta store (Phase 1
    /// cuts its `O(k)` slice), else the full `HEAD` snapshot.
    fn head_check_target(
        &self,
        tx: &TxHandle,
        delta: bool,
    ) -> Result<CheckTarget, CompilerPoolError> {
        if delta {
            let snapshot_id = self
                .with_store(|s| {
                    let head = s.get_ref(&tx.target_ref)?;
                    s.get_commit(&head).map(|c| c.snapshot_id)
                })?
                .map_err(CommitError::from)?;
            Ok(CheckTarget::Delta(snapshot_id))
        } else {
            Ok(CheckTarget::Full(Arc::new(self.head_snapshot_of(tx)?)))
        }
    }

    /// Phase 2 of `checked` (the caller holds the commit lock): the `O(k)` [`phase2_cas_delta`]
    /// on a delta store, else the full-snapshot [`phase2_cas`] against `base`.
    #[expect(
        clippy::too_many_arguments,
        reason = "the phase-2 inputs plus the committing tx's own pins; a struct would only rename them"
    )]
    fn phase2(
        &self,
        store: &mut dyn ObjectStore,
        tx: &TxHandle,
        base: &Snapshot,
        checked: &Checked,
        meta: &CommitMeta,
        policy: Option<(
            &sace_model::policy::CallerPolicyScope,
            Option<&std::path::Path>,
        )>,
        pins: CommitPins<'_>,
    ) -> Result<Landing, CommitError> {
        let adapter = self.guard_adapter.as_ref();
        let phase2_delta = |store: &mut dyn ObjectStore, checked: &CheckedDeltaTx| {
            if let Some((caller, repo_root)) = policy {
                sace_engine::phase2_cas_delta_with_policy(
                    store,
                    adapter,
                    tx,
                    checked,
                    meta,
                    caller,
                    pins,
                    |store, snapshot_id| {
                        sace_mcp::McpServer::load_repo_policy_at_snapshot(
                            store,
                            snapshot_id,
                            repo_root,
                        )
                        .map(|policy| {
                            let classify: sace_engine::policy::TestClassifier =
                                sace_mcp::runner_impact::is_test;
                            (policy, classify)
                        })
                        .map_err(CommitError::PolicyUnavailable)
                    },
                )
            } else {
                phase2_cas_delta(store, adapter, tx, checked, meta, pins)
            }
        };
        if let (Some((caller, repo_root)), Checked::Full(checked)) = (policy, checked) {
            let head = store.get_ref(&tx.target_ref)?;
            let snapshot_id = store.get_commit(&head)?.snapshot_id;
            let repo_policy =
                sace_mcp::McpServer::load_repo_policy_at_snapshot(store, &snapshot_id, repo_root)
                    .map_err(CommitError::PolicyUnavailable)?;
            CommitEngine::check_commit_policy_with_adapter(
                store,
                tx,
                &snapshot_id,
                &checked.derived_writes,
                &repo_policy,
                caller,
                sace_mcp::runner_impact::is_test,
                Some(adapter),
            )?;
        }
        Ok(match checked {
            Checked::Full(checked) => match phase2_cas(store, adapter, tx, base, checked, meta)? {
                Phase2Outcome::Landed {
                    commit,
                    fast_forward,
                } => Landing::Landed {
                    commit,
                    fast_forward,
                },
                Phase2Outcome::Stale {
                    head_commit,
                    head_snapshot,
                } => Landing::Stale {
                    head_commit,
                    next: CheckTarget::Full(Arc::new(head_snapshot)),
                },
            },
            Checked::Delta(checked) => match phase2_delta(store, checked)? {
                Phase2DeltaOutcome::Landed {
                    commit,
                    fast_forward,
                } => Landing::Landed {
                    commit,
                    fast_forward,
                },
                Phase2DeltaOutcome::Stale {
                    head_commit,
                    head_snapshot_id,
                } => Landing::Stale {
                    head_commit,
                    next: CheckTarget::Delta(head_snapshot_id),
                },
            },
        })
    }

    async fn two_phase_commit_mode(
        &self,
        tx: &TxHandle,
        meta: &CommitMeta,
        inline: bool,
        reads: Option<&sace_mcp::apply_edits::ApplyReadSet>,
        policy: Option<(
            &sace_model::policy::CallerPolicyScope,
            &crate::registry::RepoEntry,
        )>,
        preconditions: &CommitPreconditions,
    ) -> Result<CommitOutcome, CompilerPoolError> {
        /// Run one slice load in a committed WAL view, then close it before compiler validation.
        fn read_phase1_snapshot<T>(
            committer: &RepoCommitter,
            db_path: Option<&std::path::Path>,
            read: impl FnOnce(&dyn ObjectStore) -> T,
        ) -> Result<T, CompilerPoolError> {
            if let Some(path) = db_path {
                let reader = sace_store_sqlite::SqliteStore::open_status_reader(path)
                    .map_err(CommitError::from)?;
                return Ok(read(&reader));
            }
            committer.with_store(|store| read(store))
        }

        if tx.staged_len() == 0 && tx.order_touched.is_empty() {
            return Ok(CommitOutcome::Rejected(CommitError::EmptyTransaction(
                tx.tx_id,
            )));
        }
        // Delta stores (`SqliteStore`) never materialize a full snapshot: `base` is the `O(k)`
        // closure slice staged bodies are re-extracted against, Phase 1 validates an `O(k)`
        // slice of the checked snapshot and Phase 2 lands an `O(k)` delta commit. Full-snapshot
        // stores (`MemoryStore`) keep the whole base (Phase 2's write-conflict yardstick).
        let db_path = policy.map(|(_, entry)| entry.db_path.as_path());
        let policy = policy.map(|(caller, entry)| (caller, entry.repo_root.as_deref()));
        let delta = db_path.is_some() || self.with_store(|s| s.supports_delta_commit())?;
        let (base, mut check) = if delta {
            let slice = read_phase1_snapshot(self, db_path, |s| {
                load_reanalysis_slice_delta(s, self.guard_adapter.as_ref(), tx)
            })??;
            (
                Arc::new(slice),
                CheckTarget::Delta(tx.base_snapshot_id.clone()),
            )
        } else {
            let base_id = tx.base_snapshot_id.clone();
            let base = Arc::new(
                self.with_store(|s| s.get_snapshot(&base_id))?
                    .map_err(CommitError::from)?,
            );
            if let Some(max_symbols) = self.max_symbols
                && base.symbols.len() > max_symbols
            {
                return Ok(CommitOutcome::TooLarge {
                    symbols: base.symbols.len(),
                    max_symbols,
                });
            }
            let check = CheckTarget::Full(Arc::clone(&base));
            (base, check)
        };
        let mut prepared: Option<Arc<TxHandle>> = None;
        let mut phase1_runs = 0u32;
        let mut rebases = 0u32;
        let mut locked = false;
        loop {
            // The final pessimistic attempt holds the commit lock from here through Phase 2
            // and validates against the HEAD nobody else can move meanwhile.
            let held = if locked {
                let guard = self.lock_commit().await;
                check = self.head_check_target(tx, delta)?;
                Some(guard)
            } else {
                None
            };
            // Phase 1: pooled worker, NO store lock (and, optimistically, no commit lock) held.
            let mut lease = self.pool.acquire().await?;
            let reanalyzed = if let Some(p) = &prepared {
                Arc::clone(p)
            } else {
                let (b, t) = (Arc::clone(&base), tx.clone());
                match lease
                    .run_mode(inline, move |a| reanalyze_tx(a, &b, &t))
                    .await?
                {
                    Ok(t) => Arc::clone(prepared.insert(Arc::new(t))),
                    Err(e) => return Ok(CommitOutcome::Rejected(e)),
                }
            };
            let checked = match &check {
                CheckTarget::Full(snapshot) => {
                    let (c, t) = (Arc::clone(snapshot), Arc::clone(&reanalyzed));
                    lease
                        .run_mode(inline, move |a| {
                            CommitEngine::phase1_check_full(
                                a,
                                &c,
                                &t.writes,
                                &t.order_touched,
                                t.container_ops(),
                            )
                        })
                        .await?
                        .map(Checked::Full)
                }
                CheckTarget::Delta(check_snap_id) => {
                    // Close the read snapshot before validating the slice on the worker.
                    let slice = read_phase1_snapshot(self, db_path, |s| {
                        load_check_slice_delta(
                            s,
                            self.guard_adapter.as_ref(),
                            &reanalyzed,
                            check_snap_id,
                        )
                    })??;
                    let t = Arc::clone(&reanalyzed);
                    lease
                        .run_mode(inline, move |a| phase1_check_delta_on_slice(a, &t, slice))
                        .await?
                        .map(|c| Checked::Delta(Box::new(c)))
                }
            };
            drop(lease);
            phase1_runs += 1;
            let checked = match checked {
                Ok(c) => c,
                Err(e) => return Ok(CommitOutcome::Rejected(e)),
            };

            // Phase 2: serialized, compiler-free CAS against the latest HEAD. A transient
            // `SQLITE_BUSY` ("database is locked", another connection of the same WAL DB won a
            // write race) is retried in place: every write before the final ref CAS is
            // content-addressed and the CAS itself rolls back on failure, so a retry can never
            // land the tx twice.
            let mut held = held;
            let mut transient = 0u32;
            let landed = loop {
                let commit_guard = match held.take() {
                    Some(guard) => guard,
                    None => self.lock_commit().await,
                };
                let landed = self.with_store(|store| {
                    if let Some(reads) = reads
                        && let Some(conflict) = reads.conflict(store, &reanalyzed)?
                    {
                        return Ok(Landing::ReadConflict(conflict));
                    }
                    // `sace.toml` (#142) on the merged view at the head this lands on, under the
                    // same lock as the CAS: no commit can change the file in between.
                    if let Err(issues) =
                        sace_mcp::repo_config::snapshot::check_commit(&*store, &reanalyzed)
                    {
                        return Ok(Landing::ConfigRefused(issues));
                    }
                    // Explicit preconditions (a passing queued test's snapshot) against the head
                    // this lands on, under the same lock as the CAS: nothing can move it between.
                    if preconditions.required_tested_snapshot.is_some() {
                        let landing = store.get_ref(&reanalyzed.target_ref)?;
                        let landing_snapshot = store.get_commit(&landing)?.snapshot_id;
                        if let Err(failed) = preconditions.check(&landing, &landing_snapshot) {
                            return Ok(Landing::PreconditionFailed(failed));
                        }
                    }
                    let pins = CommitPins {
                        release: &preconditions.release_pins,
                        exclude: &preconditions.exclude_pins,
                    };
                    self.phase2(store, &reanalyzed, &base, &checked, meta, policy, pins)
                })?;
                match &landed {
                    Err(CommitError::Store(e))
                        if transient < MAX_TRANSIENT_STORE_RETRIES
                            && is_transient_store_error(e) =>
                    {
                        transient += 1;
                        self.transient_retries.fetch_add(1, Ordering::Relaxed);
                        if locked {
                            held = Some(commit_guard);
                        } else {
                            drop(commit_guard);
                        }
                        tokio::time::sleep(Duration::from_millis(1 << transient.min(6))).await;
                    }
                    _ => break landed,
                }
            };
            match landed {
                Ok(Landing::ConfigRefused(issues)) => {
                    return Ok(CommitOutcome::ConfigRefused(issues));
                }
                Ok(Landing::PreconditionFailed(failed)) => {
                    return Ok(CommitOutcome::PreconditionFailed(failed));
                }
                Ok(Landing::ReadConflict(conflict)) => {
                    return Ok(CommitOutcome::ReadConflict(conflict));
                }
                Ok(Landing::Landed {
                    commit,
                    fast_forward,
                }) => {
                    let path = if rebases > 0 {
                        Phase2Path::Revalidated
                    } else if fast_forward {
                        Phase2Path::FastForward
                    } else {
                        Phase2Path::Orthogonal
                    };
                    return Ok(CommitOutcome::Committed {
                        commit,
                        path,
                        phase1_runs,
                    });
                }
                Ok(Landing::Stale { head_commit, next }) => {
                    if rebases >= self.max_auto_rebases {
                        if self.locked_fallback && !locked {
                            locked = true;
                            rebases += 1;
                            continue;
                        }
                        return Ok(CommitOutcome::NeedsRebase {
                            head_commit,
                            conflicting_symbols: Vec::new(),
                            conflicting_containers: Vec::new(),
                            reason: format!(
                                "HEAD changed a dependency, impacted caller or container of this tx ({rebases} auto-rebases tried)"
                            ),
                        });
                    }
                    rebases += 1;
                    check = next;
                }
                Err(CommitError::WriteConflict(ids)) => {
                    return Ok(CommitOutcome::NeedsRebase {
                        head_commit: self.head_of(tx)?,
                        conflicting_symbols: ids,
                        conflicting_containers: Vec::new(),
                        reason: "written symbols were concurrently modified on HEAD".into(),
                    });
                }
                Err(CommitError::ContainerConflict(ids)) => {
                    return Ok(CommitOutcome::NeedsRebase {
                        head_commit: self.head_of(tx)?,
                        conflicting_symbols: Vec::new(),
                        conflicting_containers: ids,
                        reason: "touched containers were concurrently changed on HEAD".into(),
                    });
                }
                Err(CommitError::Store(StoreError::CasFailed { .. })) => {
                    return Ok(CommitOutcome::NeedsRebase {
                        head_commit: self.head_of(tx)?,
                        conflicting_symbols: Vec::new(),
                        conflicting_containers: Vec::new(),
                        reason: "ref moved outside this repo's commit lock".into(),
                    });
                }
                Err(e @ CommitError::Store(_)) => return Err(CompilerPoolError::Commit(e)),
                Err(e) => return Ok(CommitOutcome::Rejected(e)),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{
        CommitOutcome, CompilerPool, CompilerPoolConfig, CompilerPoolError, Phase2Path,
        RepoCommitter, SharedStore,
    };
    use axum::response::IntoResponse;
    use sace_engine::{
        CommitError, CommitMeta, CompatClass, LanguageAdapter, MemoryStore, ObjectStore,
        SoundnessMode, TxHandle,
    };
    use sace_model::{
        Container, ContainerId, Contract, DependencyEdge, Diagnostic, EdgeKind, ProjectedContainer,
        Snapshot, SymbolId, SymbolVersion,
    };
    use std::collections::{BTreeMap, BTreeSet};
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::{Arc, Mutex};
    use std::time::Duration;
    use tokio::sync::{mpsc, oneshot};

    /// Test adapter: a body line `expects <callee> <surface>` requires `callee`'s contract
    /// surface to equal `<surface>`. Tracks concurrent `validate_scoped` calls; each call holds
    /// its worker until `hold_until_peak` calls overlap (bounded), proving real parallelism.
    #[derive(Debug, Default)]
    struct TestAdapter {
        hold_until_peak: usize,
        in_flight: AtomicUsize,
        peak: AtomicUsize,
        validations: AtomicUsize,
        phase1_writer: std::sync::OnceLock<std::sync::Weak<Mutex<dyn ObjectStore>>>,
        phase1_checks: AtomicUsize,
        caller_gate: Option<mpsc::UnboundedSender<oneshot::Sender<()>>>,
    }

    impl TestAdapter {
        fn holding_until(peak: usize) -> Self {
            Self {
                hold_until_peak: peak,
                ..Self::default()
            }
        }
    }

    impl LanguageAdapter for TestAdapter {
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
        fn impacted(&self, snapshot: &Snapshot, target: &SymbolId) -> BTreeSet<SymbolId> {
            snapshot
                .live_symbols()
                .filter(|(_, sv)| sv.resolved_deps().contains(target))
                .map(|(id, _)| id.clone())
                .collect()
        }
        fn validate_scoped(
            &self,
            overlay: &Snapshot,
            to_check: &BTreeSet<SymbolId>,
        ) -> Result<(), Vec<Diagnostic>> {
            let now = self.in_flight.fetch_add(1, Ordering::SeqCst) + 1;
            self.peak.fetch_max(now, Ordering::SeqCst);
            self.validations.fetch_add(1, Ordering::SeqCst);
            if let Some(gate) = &self.caller_gate
                && to_check.contains("g")
            {
                let (resume, wait) = oneshot::channel();
                if gate.send(resume).is_ok() {
                    let _ = wait.blocking_recv();
                }
            }
            for _ in 0..5_000 {
                if self.peak.load(Ordering::SeqCst) >= self.hold_until_peak {
                    break;
                }
                std::thread::sleep(Duration::from_millis(1));
            }
            let mut diags = Vec::new();
            for sid in to_check {
                let Some(sv) = overlay.symbols.get(sid).filter(|sv| sv.alive) else {
                    continue;
                };
                for line in sv.body.lines() {
                    let mut parts = line.splitn(3, ' ');
                    if parts.next() != Some("expects") {
                        continue;
                    }
                    let (Some(callee), Some(want)) = (parts.next(), parts.next()) else {
                        continue;
                    };
                    let got = overlay
                        .symbols
                        .get(callee)
                        .filter(|c| c.alive)
                        .map(|c| c.contract.surface.clone());
                    if got.as_deref() != Some(want) {
                        diags.push(Diagnostic {
                            symbol_id: sid.clone(),
                            line: 1,
                            message: format!("`{sid}` expects `{callee}: {want}`, got {got:?}"),
                            suggestion: None,
                        });
                    }
                }
            }
            self.in_flight.fetch_sub(1, Ordering::SeqCst);
            if diags.is_empty() { Ok(()) } else { Err(diags) }
        }
        fn analysis_seed_patterns(&self, _: &SymbolVersion) -> Vec<String> {
            if let Some(writer) = self.phase1_writer.get() {
                // Both Phase 1 slice loads evaluate contract peers on the guard adapter.
                assert!(
                    writer.upgrade().unwrap().try_lock().is_ok(),
                    "Phase 1 closure load held the MCP writer mutex"
                );
                self.phase1_checks.fetch_add(1, Ordering::Relaxed);
            }
            Vec::new()
        }

        fn project_container(
            &self,
            _snapshot: &Snapshot,
            _container_id: &ContainerId,
        ) -> Result<ProjectedContainer, String> {
            Err("projection unsupported by the test adapter".into())
        }
    }

    fn sym(id: &str, ctr: &str, body: &str, surface: &str, deps: &[&str]) -> SymbolVersion {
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
            doc: String::new(),
            contract: Contract::new("test", surface),
            refs: deps
                .iter()
                .map(|d| DependencyEdge {
                    to: (*d).to_string(),
                    kind: EdgeKind::Calls,
                })
                .collect(),
            order_rank: 0,
            body_hash: String::new(),
            version_hash: String::new(),
            body_commit: String::new(),
            meta_commit: String::new(),
            last_commit: String::new(),
            // Root symbols carry `sym_ver <= root seq (0)`; commits stamp `sym_ver = seq`.
            sym_ver: 0,
            source_line: None,
        };
        sv.rehash();
        sv
    }

    /// `MemoryStore` on `main` holding containers `ctrs` with `syms`.
    fn repo(ctrs: &[&str], syms: Vec<SymbolVersion>) -> Arc<Mutex<MemoryStore>> {
        let mut containers = BTreeMap::new();
        for c in ctrs {
            let mut ctr = Container::new(*c, "test", "module", format!("{c}.test"), false);
            ctr.members = syms
                .iter()
                .filter(|sv| sv.container_id == *c)
                .map(|sv| sv.symbol_id.clone())
                .collect();
            ctr.rehash();
            containers.insert((*c).to_string(), ctr);
        }
        let symbols = syms
            .into_iter()
            .map(|sv| (sv.symbol_id.clone(), sv))
            .collect();
        let (store, _) =
            MemoryStore::init_with_root(Snapshot::from_maps(symbols, containers), "main");
        Arc::new(Mutex::new(store))
    }

    /// An open tx on `main`'s current HEAD staging `writes`.
    fn tx_on_head<S: ObjectStore + ?Sized>(
        store: &Mutex<S>,
        tx_id: u64,
        writes: Vec<SymbolVersion>,
    ) -> TxHandle {
        let s = store.lock().unwrap();
        let base_commit = s.get_ref("main").unwrap();
        let base_snapshot_id = s.get_commit(&base_commit).unwrap().snapshot_id;
        TxHandle {
            tx_id,
            agent_id: format!("agent-{tx_id}"),
            target_ref: "main".into(),
            base_commit,
            base_snapshot_id,
            writes: writes
                .into_iter()
                .map(|sv| (sv.symbol_id.clone(), sv))
                .collect(),
            order_touched: BTreeSet::new(),
            contract_overrides: BTreeMap::new(),
            container_writes: BTreeMap::new(),
            deleted_containers: BTreeSet::new(),
            container_bases: BTreeMap::new(),
            unresolved_ratchet: sace_engine::UnresolvedRatchet::Off,
        }
    }

    fn committer(
        store: &Arc<Mutex<MemoryStore>>,
        adapter: &Arc<dyn LanguageAdapter>,
        max_workers: usize,
    ) -> RepoCommitter {
        let config = CompilerPoolConfig {
            max_workers,
            max_queue_depth: 64,
            retry_after_secs: 1,
        };
        let shared: SharedStore = store.clone();
        RepoCommitter::new(
            shared,
            CompilerPool::with_shared_adapter(config, adapter),
            Arc::clone(adapter),
        )
    }

    #[tokio::test]
    async fn mcp_phase1_closure_reads_release_writer() {
        let dir = std::env::temp_dir().join(format!("sace-phase1-reader-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let clock: Arc<dyn sace_engine::Clock> = Arc::new(sace_engine::SimClock::new(1));
        let registry = crate::registry::RepoRegistry::open(
            crate::registry::RegistryConfig::new(&dir),
            Arc::clone(&clock),
        )
        .unwrap();
        let entry = registry.new_entry("reader", None, Vec::new()).unwrap();
        let seed = repo(&["c"], vec![sym("f", "c", "old", "fn()", &[])]);
        let mut sqlite = sace_store_sqlite::SqliteStore::open(&entry.db_path, 1).unwrap();
        sqlite.ensure_root(head_snapshot(&seed).1, "main").unwrap();
        drop(sqlite);

        let worker: Arc<dyn LanguageAdapter> = Arc::new(TestAdapter::default());
        let pool = CompilerPool::with_shared_adapter(CompilerPoolConfig::default(), &worker);
        let probe = Arc::new(TestAdapter::default());
        let guard: Arc<dyn LanguageAdapter> = probe.clone();
        let runtime =
            crate::repo_backend::McpRuntime::open(&entry, &pool, &guard, &clock, 60_000, 100, 0)
                .unwrap();
        let committer = runtime.committer();
        probe
            .phase1_writer
            .set(Arc::downgrade(committer.store()))
            .unwrap();
        let tx = tx_on_head(
            committer.store(),
            1,
            vec![sym("f", "c", "new", "fn()", &[])],
        );
        let handle = tokio::runtime::Handle::current();
        let outcome = tokio::task::spawn_blocking(move || {
            runtime.committer().two_phase_commit_scoped(
                &handle,
                &tx,
                &CommitMeta::default(),
                None,
                (
                    &sace_model::policy::CallerPolicyScope::unrestricted_admin(),
                    &entry,
                ),
                &super::CommitPreconditions::default(),
            )
        })
        .await
        .unwrap()
        .unwrap();
        assert!(matches!(outcome, CommitOutcome::Committed { .. }));
        assert_eq!(probe.phase1_checks.load(Ordering::Relaxed), 2);
        let _ = std::fs::remove_dir_all(dir);
    }

    #[tokio::test]
    async fn tested_snapshot_precondition_refuses_a_moved_tip_and_writes_nothing() {
        let dir =
            std::env::temp_dir().join(format!("sace-tested-precondition-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let clock: Arc<dyn sace_engine::Clock> = Arc::new(sace_engine::SimClock::new(1));
        let registry = crate::registry::RepoRegistry::open(
            crate::registry::RegistryConfig::new(&dir),
            Arc::clone(&clock),
        )
        .unwrap();
        let entry = registry
            .new_entry("precondition", None, Vec::new())
            .unwrap();
        let seed = repo(&["c"], vec![sym("f", "c", "old", "fn()", &[])]);
        let mut sqlite = sace_store_sqlite::SqliteStore::open(&entry.db_path, 1).unwrap();
        sqlite.ensure_root(head_snapshot(&seed).1, "main").unwrap();
        drop(sqlite);
        let worker: Arc<dyn LanguageAdapter> = Arc::new(TestAdapter::default());
        let pool = CompilerPool::with_shared_adapter(CompilerPoolConfig::default(), &worker);
        let guard: Arc<dyn LanguageAdapter> = Arc::new(TestAdapter::default());
        let runtime =
            crate::repo_backend::McpRuntime::open(&entry, &pool, &guard, &clock, 60_000, 100, 0)
                .unwrap();
        let tx = tx_on_head(
            runtime.committer().store(),
            1,
            vec![sym("f", "c", "new", "fn()", &[])],
        );
        let tested = tx.base_snapshot_id.clone();
        let tip = tested.clone();
        let handle = tokio::runtime::Handle::current();
        let (moved, landed) = tokio::task::spawn_blocking(move || {
            let admin = sace_model::policy::CallerPolicyScope::unrestricted_admin();
            let commit = |required: &str| {
                runtime.committer().two_phase_commit_scoped(
                    &handle,
                    &tx,
                    &CommitMeta::default(),
                    None,
                    (&admin, &entry),
                    &super::CommitPreconditions {
                        required_tested_snapshot: Some(required.to_owned()),
                        ..super::CommitPreconditions::default()
                    },
                )
            };
            // The test passed on another snapshot than the tip: refused, nothing written.
            (
                commit("snapshot-the-test-ran-on").unwrap(),
                commit(&tested).unwrap(),
            )
        })
        .await
        .unwrap();
        match moved {
            CommitOutcome::PreconditionFailed(super::PreconditionFailed::TestedSnapshotMoved {
                tested_snapshot,
                head_snapshot,
                ..
            }) => {
                assert_eq!(tested_snapshot, "snapshot-the-test-ran-on");
                assert_eq!(head_snapshot, tip);
            }
            other => panic!("expected a precondition refusal, got {other:?}"),
        }
        assert!(
            matches!(landed, CommitOutcome::Committed { .. }),
            "{landed:?}"
        );
        let _ = std::fs::remove_dir_all(dir);
    }

    fn head_snapshot(store: &Mutex<MemoryStore>) -> (u64, Snapshot) {
        let (commit, snap) = store.lock().unwrap().head_snapshot("main").unwrap();
        (commit.seq, snap)
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 4)]
    async fn eight_parallel_phase1_on_four_workers_all_orthogonal_commits_land() {
        let n = 8;
        let ctrs: Vec<String> = (0..n).map(|i| format!("c{i}")).collect();
        let ctr_refs: Vec<&str> = ctrs.iter().map(String::as_str).collect();
        let syms = (0..n)
            .map(|i| sym(&format!("s{i}"), &format!("c{i}"), "v1", "fn()", &[]))
            .collect();
        let store = repo(&ctr_refs, syms);
        let probe = Arc::new(TestAdapter::holding_until(4));
        let adapter: Arc<dyn LanguageAdapter> = probe.clone();
        let committer = Arc::new(committer(&store, &adapter, 4));

        // All 8 txs share the same base: 7 of them see a moved HEAD in Phase 2.
        let txs: Vec<TxHandle> = (0..n)
            .map(|i| {
                let id = u64::try_from(i).unwrap();
                tx_on_head(
                    &store,
                    id + 1,
                    vec![sym(
                        &format!("s{i}"),
                        &format!("c{i}"),
                        &format!("v2 by tx{i}"),
                        "fn()",
                        &[],
                    )],
                )
            })
            .collect();
        let handles: Vec<_> = txs
            .into_iter()
            .map(|tx| {
                let c = Arc::clone(&committer);
                tokio::spawn(async move { c.two_phase_commit(&tx, &CommitMeta::default()).await })
            })
            .collect();
        let mut paths = Vec::new();
        for h in handles {
            match h.await.unwrap().unwrap() {
                CommitOutcome::Committed {
                    path, phase1_runs, ..
                } => {
                    assert_eq!(
                        phase1_runs, 1,
                        "orthogonal commits never re-run the compiler"
                    );
                    paths.push(path);
                }
                other => panic!("orthogonal commit must land, got {other:?}"),
            }
        }
        assert_eq!(
            probe.peak.load(Ordering::SeqCst),
            4,
            "4 Phase 1 runs overlapped, never more"
        );
        assert_eq!(probe.validations.load(Ordering::SeqCst), n);
        assert_eq!(
            paths
                .iter()
                .filter(|p| **p == Phase2Path::FastForward)
                .count(),
            1
        );
        assert_eq!(
            paths
                .iter()
                .filter(|p| **p == Phase2Path::Orthogonal)
                .count(),
            n - 1
        );

        // Zero lost updates: 8 linear commits, every write present at HEAD.
        let (seq, head) = head_snapshot(&store);
        assert_eq!(seq, 8);
        for i in 0..n {
            assert_eq!(head.symbols[&format!("s{i}")].body, format!("v2 by tx{i}"));
        }
        assert_eq!(committer.pool().idle_workers(), 4);
        assert_eq!(committer.pool().queued(), 0);
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn queue_overflow_returns_overloaded_with_retry_after() {
        let adapter: Arc<dyn LanguageAdapter> = Arc::new(TestAdapter::default());
        let pool = CompilerPool::with_shared_adapter(
            CompilerPoolConfig {
                max_workers: 1,
                max_queue_depth: 1,
                retry_after_secs: 7,
            },
            &adapter,
        );
        let held = pool.acquire().await.unwrap();
        let waiter_pool = pool.clone();
        let waiter = tokio::spawn(async move { waiter_pool.acquire().await.map(|l| l.slot()) });
        while pool.queued() < 1 {
            tokio::task::yield_now().await;
        }

        let err = pool.acquire().await.unwrap_err();
        assert_eq!(
            err,
            CompilerPoolError::Overloaded {
                retry_after_secs: 7
            }
        );
        let resp = err.into_response();
        assert_eq!(resp.status(), http::StatusCode::TOO_MANY_REQUESTS);
        assert_eq!(resp.headers()[http::header::RETRY_AFTER], "7");
        assert_eq!(
            pool.queued(),
            1,
            "a rejected request never occupies a queue slot"
        );

        drop(held);
        assert_eq!(waiter.await.unwrap().unwrap(), Some(0));
        assert_eq!(pool.queued(), 0);
        assert_eq!(pool.idle_workers(), 1);
        let mut lease = pool.acquire().await.unwrap();
        assert_eq!(
            lease.run(|a| a.language().to_string()).await.unwrap(),
            "test"
        );
    }

    /// `f: fn(i32)` in `lib`; tx A changes it to `fn(i64)`, tx B adds caller `g` (in `app`)
    /// expecting `fn(i32)`. Both pass Phase 1 on the shared base.
    fn sig_vs_caller() -> (Arc<Mutex<MemoryStore>>, TxHandle, TxHandle) {
        let store = repo(&["lib", "app"], vec![sym("f", "lib", "v1", "fn(i32)", &[])]);
        let sig_change = tx_on_head(&store, 1, vec![sym("f", "lib", "v2", "fn(i64)", &[])]);
        let caller_add = tx_on_head(
            &store,
            2,
            vec![sym("g", "app", "expects f fn(i32)", "fn()", &["f"])],
        );
        (store, sig_change, caller_add)
    }

    fn assert_rejected_by_revalidation(outcome: &CommitOutcome) {
        match outcome {
            CommitOutcome::Rejected(CommitError::ValidationFailed(diags)) => {
                assert!(diags.iter().any(|d| d.symbol_id == "g"), "{diags:?}");
            }
            other => panic!("conflicting commit must be rejected, got {other:?}"),
        }
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn phase2_cas_catches_signature_change_vs_concurrent_caller_add() {
        let meta = CommitMeta::default();

        // Signature change lands first: the caller-add is stale on its dependency face.
        let (store, sig_change, caller_add) = sig_vs_caller();
        let adapter: Arc<dyn LanguageAdapter> = Arc::new(TestAdapter::default());
        let c = committer(&store, &adapter, 4);
        assert!(matches!(
            c.two_phase_commit(&sig_change, &meta).await.unwrap(),
            CommitOutcome::Committed {
                path: Phase2Path::FastForward,
                ..
            }
        ));
        assert_rejected_by_revalidation(&c.two_phase_commit(&caller_add, &meta).await.unwrap());
        let (seq, head) = head_snapshot(&store);
        assert_eq!(seq, 1);
        assert!(!head.symbols.contains_key("g"));

        // Caller-add lands first: the signature change is stale on its new impacted caller.
        let (store, sig_change, caller_add) = sig_vs_caller();
        let c = committer(&store, &adapter, 4);
        assert!(matches!(
            c.two_phase_commit(&caller_add, &meta).await.unwrap(),
            CommitOutcome::Committed { .. }
        ));
        assert_rejected_by_revalidation(&c.two_phase_commit(&sig_change, &meta).await.unwrap());
        let (seq, head) = head_snapshot(&store);
        assert_eq!(seq, 1);
        assert_eq!(head.symbols["f"].contract.surface, "fn(i32)");

        // Without auto-rebase the overlap surfaces as NeedsRebase (tx left open).
        let (store, sig_change, caller_add) = sig_vs_caller();
        let c = committer(&store, &adapter, 4).with_max_auto_rebases(0);
        c.two_phase_commit(&sig_change, &meta).await.unwrap();
        assert!(matches!(
            c.two_phase_commit(&caller_add, &meta).await.unwrap(),
            CommitOutcome::NeedsRebase { .. }
        ));

        // With the locked fallback the same overlap is re-validated against HEAD under the
        // commit lock (guaranteed progress) instead of bouncing back as NeedsRebase.
        let (store, sig_change, caller_add) = sig_vs_caller();
        let c = committer(&store, &adapter, 4)
            .with_max_auto_rebases(0)
            .with_locked_fallback(true);
        c.two_phase_commit(&sig_change, &meta).await.unwrap();
        assert_rejected_by_revalidation(&c.two_phase_commit(&caller_add, &meta).await.unwrap());

        // Truly concurrent: exactly one lands and HEAD stays globally valid.
        let (store, sig_change, caller_add) = sig_vs_caller();
        let c = Arc::new(committer(&store, &adapter, 4));
        let (c1, c2) = (Arc::clone(&c), Arc::clone(&c));
        let a = tokio::spawn(async move {
            c1.two_phase_commit(&sig_change, &CommitMeta::default())
                .await
        });
        let b = tokio::spawn(async move {
            c2.two_phase_commit(&caller_add, &CommitMeta::default())
                .await
        });
        let outcomes = [a.await.unwrap().unwrap(), b.await.unwrap().unwrap()];
        let landed = outcomes
            .iter()
            .filter(|o| matches!(o, CommitOutcome::Committed { .. }))
            .count();
        assert_eq!(landed, 1, "{outcomes:?}");
        let (seq, head) = head_snapshot(&store);
        assert_eq!(seq, 1);
        let all: BTreeSet<SymbolId> = head.live_symbols().map(|(id, _)| id.clone()).collect();
        assert!(adapter.validate_scoped(&head, &all).is_ok());
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn optimistic_retries_leave_the_commit_lock_free() {
        let (store, _, _) = sig_vs_caller();
        let (gate, mut entered) = mpsc::unbounded_channel();
        let adapter: Arc<dyn LanguageAdapter> = Arc::new(TestAdapter {
            caller_gate: Some(gate),
            ..TestAdapter::default()
        });
        let committer = Arc::new(committer(&store, &adapter, 2).with_max_auto_rebases(1));
        let caller = tx_on_head(&store, 1, vec![sym("g", "app", "caller", "fn()", &["f"])]);
        let slow_commit = {
            let committer = Arc::clone(&committer);
            tokio::spawn(async move {
                committer
                    .two_phase_commit(&caller, &CommitMeta::default())
                    .await
            })
        };
        let deadline = Duration::from_secs(10);
        for (id, surface) in [(2, "fn(i64)"), (3, "fn(i32)")] {
            let release = tokio::time::timeout(deadline, entered.recv())
                .await
                .expect("caller reached the validation gate")
                .unwrap();
            let change = tx_on_head(&store, id, vec![sym("f", "lib", surface, surface, &[])]);
            let outcome = tokio::time::timeout(
                deadline,
                committer.two_phase_commit(&change, &CommitMeta::default()),
            )
            .await
            .expect("another commit can land while validation is paused")
            .unwrap();
            assert!(matches!(outcome, CommitOutcome::Committed { .. }));
            release.send(()).unwrap();
        }

        let outcome = tokio::select! {
            result = slow_commit => result.unwrap().unwrap(),
            Some(_release) = entered.recv() => panic!("retry exhaustion started a third validation"),
            () = tokio::time::sleep(deadline) => panic!("stale commit did not return"),
        };
        assert!(matches!(outcome, CommitOutcome::NeedsRebase { .. }));
        let (seq, head) = head_snapshot(&store);
        assert_eq!(seq, 2);
        assert!(!head.symbols.contains_key("g"));
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn same_symbol_write_conflict_needs_rebase() {
        let store = repo(&["lib"], vec![sym("f", "lib", "v1", "fn()", &[])]);
        let adapter: Arc<dyn LanguageAdapter> = Arc::new(TestAdapter::default());
        let c = committer(&store, &adapter, 2);
        let a = tx_on_head(&store, 1, vec![sym("f", "lib", "v2 a", "fn()", &[])]);
        let b = tx_on_head(&store, 2, vec![sym("f", "lib", "v2 b", "fn()", &[])]);
        let meta = CommitMeta::default();
        assert!(matches!(
            c.two_phase_commit(&a, &meta).await.unwrap(),
            CommitOutcome::Committed { .. }
        ));
        match c.two_phase_commit(&b, &meta).await.unwrap() {
            CommitOutcome::NeedsRebase {
                conflicting_symbols,
                ..
            } => assert_eq!(conflicting_symbols, vec!["f".to_string()]),
            other => panic!("expected NeedsRebase, got {other:?}"),
        }
        assert_eq!(head_snapshot(&store).1.symbols["f"].body, "v2 a");
    }
}
