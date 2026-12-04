//! Sandboxed `run_tests`: project a snapshot (an open staged tx, or a committed ref) into an
//! ephemeral scratch workspace and run ONE explicit command in it, with a hard timeout and
//! bounded output.
//!
//! **Sparse overlay materialization** (works on 61k-file / multi-GB monorepos): only the
//! directories that are ancestors of a projected or deleted file, or of any snapshot source file
//! in the same PACKAGE as one (nearest ancestor holding a manifest such as `package.json` or
//! `Cargo.toml`; the whole repo when there is none) (`touched dirs`) are real directories in the
//! scratch workspace. Every other
//! directory of `repo_root` (`node_modules`, `cdk.out`, `.venv`, docs, assets) is ONE symlink.
//! Untouched files in touched dirs are COPIED with `std::fs::copy`, which is a copy-on-write
//! clone where the filesystem supports it (`fclonefileat` on APFS; `copy_file_range`, which
//! reflinks on btrfs / XFS, on Linux) and a plain byte copy elsewhere; module resolvers that
//! follow `realpath` (Node, `tsgo`) therefore never escape into `repo_root`. Only files above
//! [`COPY_MAX_BYTES`] past the per-run [`LARGE_COPY_BUDGET_BYTES`] are still hard-linked
//! (`hardlinked_files`; a symlink across devices). Projected files are written as brand-new files
//! (never through a link); deleted containers' files are simply absent. A small snapshot projects every container (`full` mode, so the
//! workspace always reflects the snapshot even when `repo_root` is stale); above
//! [`FULL_PROJECTION_MAX_CONTAINERS`] containers only the containers that differ from the
//! imported root snapshot, the tx's touched containers and their callers are projected
//! (`delta` mode) from an `O(k)` closure snapshot.
//!
//! Delta mode assumes `repo_root` holds the imported root snapshot (what `--import` read). When
//! `gc_sweep` has reclaimed that snapshot, runs fall back to `full` (with `projection_note`);
//! files of containers deleted since import can then no longer be told apart from non-source
//! files and reappear from `repo_root`.
//!
//! Safety properties:
//! - **No shell**: `command` + `args` are passed straight to `execve` (no interpolation).
//! - **`repo_root` is never written by SACE**: nothing is ever written through a link.
//! - **Write isolation of touched dirs**: every file in a touched directory (the edited files'
//!   siblings, the whole package of an edited file, the repo root) is an independent inode, so a
//!   test command that overwrites, truncates, appends to, renames or deletes it never changes
//!   `repo_root`. The residual write paths are exactly (a) writes INTO a symlinked untouched
//!   directory (the price of an `O(touched dirs)` workspace: dependency trees, docs, other
//!   packages), (b) in-place rewrites of a hard-linked over-budget large file
//!   (`hardlinked_files`, 0 unless touched dirs hold more than [`LARGE_COPY_BUDGET_BYTES`] of
//!   files above [`COPY_MAX_BYTES`]) and (c) writes through a symlink that `repo_root` itself
//!   keeps in a touched dir: it is recreated verbatim, so a relative target resolves inside the
//!   sandbox but an absolute one (or one climbing out via `..`) still names the real file.
//!   `.git` / caches are skipped, untouched build-output and
//!   tool-cache dirs ([`BUILD_OUTPUT_DIRS`]) are recreated in the sandbox, and
//!   `PYTHONDONTWRITEBYTECODE=1` is set to keep common tools from writing through (a).
//! - **Build outputs stay in the sandbox**: in every touched directory (the repo root and each
//!   package holding a projected / deleted file) untouched [`BUILD_OUTPUT_DIRS`] (`target`,
//!   `dist`, `build`, `.next`, `coverage`, ...) are omitted instead of symlinked, so `tsc` /
//!   `cargo` / bundlers create fresh ones inside the workspace; and EVERY command (also
//!   `sh -c "cargo test"`) gets `CARGO_TARGET_DIR` = [`isolated_cargo_target_dir`], outside
//!   `repo_root`.
//! - **Zero leaked temp dirs**: the scratch dir is removed by a RAII guard on every exit path
//!   (success, error, timeout, panic unwind); removal never follows links.
//! - **GC pin safety**: a committed-ref run pins its snapshot (`test:<pid>:<seq>`) before reading
//!   it and unpins in a RAII guard. A staged-tx run reads only the tx's own pinned base.
//! - **Bounded resources**: the child runs in its own process group and the whole group is
//!   killed on timeout; stdout / stderr are drained on bounded reader threads that are never
//!   joined unboundedly.

#[cfg(test)]
use crate::runner_port::quint_test_call;
pub use crate::runner_port::{
    apply_impact_plan, apply_impact_plan_in, apply_in_suite, cargo_package_of, scope_to_packages,
    test_runner_kind,
};
use crate::runner_port::{exe_name, flag_value, full_run, with_local_runner};
use crate::{McpServer, ToolResponse, str_param, string_list, to_json};
use sace_engine::slice::{MemberIndex, strip_banner, text_changed_containers};
use sace_engine::{LanguageAdapter, ObjectStore, WarningDelivery, validate_container_path};
use sace_model::{Commit, ContainerId, Snapshot};
use serde::Serialize;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{Read, Write as _};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::mpsc;
use std::thread;
use std::time::{Duration, Instant};

pub const DEFAULT_TIMEOUT_MS: u64 = 60_000;
pub const MIN_TIMEOUT_MS: u64 = 1_000;
pub const MAX_TIMEOUT_MS: u64 = 300_000;
pub const DEFAULT_MAX_OUTPUT_BYTES: usize = 65_536;
pub const MIN_MAX_OUTPUT_BYTES: usize = 1_024;
pub const MAX_MAX_OUTPUT_BYTES: usize = 262_144;

/// `auto` projection mode projects every container up to this many, else only the delta.
pub const FULL_PROJECTION_MAX_CONTAINERS: usize = 2_048;

/// Untouched files of touched dirs up to this size are always copied (a copy-on-write clone
/// where the filesystem supports it); larger ones draw on [`LARGE_COPY_BUDGET_BYTES`].
pub const COPY_MAX_BYTES: u64 = 8 * 1024 * 1024;

/// Per-run byte budget for copying untouched files above [`COPY_MAX_BYTES`] into touched dirs
/// (free on APFS / reflink filesystems, a real copy on ext4): past it a large file is hard-linked
/// (`hardlinked_files`), the only file-level write path back into `repo_root`.
pub const LARGE_COPY_BUDGET_BYTES: u64 = 64 * 1024 * 1024;

/// Directories never linked or copied into the scratch workspace (VCS metadata, lint caches).
/// Build-output directories are handled separately by [`BUILD_OUTPUT_DIRS`].
const SKIP_DIRS: &[&str] = &[".git", ".hg", ".svn", ".mypy_cache", ".ruff_cache"];

/// Files marking a package / project root: source dirs of a package holding a projected file
/// are mirrored, other packages are symlinked whole.
const PACKAGE_MANIFESTS: &[&str] = &[
    "Package.swift",
    "lakefile.lean",
    "lakefile.toml",
    "package.json",
    "tsconfig.json",
    "deno.json",
    "Cargo.toml",
    "pyproject.toml",
    "setup.py",
    "setup.cfg",
    "go.mod",
    "pom.xml",
    "build.gradle",
    "build.gradle.kts",
    "Gemfile",
    "composer.json",
];

/// How long reader threads may take to hit EOF after the child (group) is gone.
const READER_GRACE: Duration = Duration::from_secs(2);

static NEXT_RUN: AtomicU64 = AtomicU64::new(0);

/// How much of the snapshot to project (`run_tests` `projection` parameter).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProjectionMode {
    /// `full` up to [`FULL_PROJECTION_MAX_CONTAINERS`] containers, else `delta`.
    Auto,
    /// Project every container of the snapshot.
    Full,
    /// Project only containers that differ from the imported root snapshot (plus a staged tx's
    /// touched containers and their callers); everything else comes from `repo_root`.
    Delta,
}

impl ProjectionMode {
    pub fn parse(raw: Option<&str>) -> Result<Self, String> {
        match raw {
            None | Some("auto") => Ok(Self::Auto),
            Some("full") => Ok(Self::Full),
            Some("delta") => Ok(Self::Delta),
            Some(other) => Err(format!(
                "unknown projection `{other}` (expected auto | full | delta)"
            )),
        }
    }
}

/// What to project into the workspace.
#[derive(Debug, Clone)]
pub struct Materialization {
    /// Snapshot (full, or an `O(k)` closure) holding every container to project.
    pub snapshot: Snapshot,
    /// Containers to project (`None`: every container of `snapshot`).
    pub project: Option<BTreeSet<ContainerId>>,
    /// Relative files of `repo_root` the snapshot deleted (left out of the overlay).
    pub deleted_paths: BTreeSet<String>,
    /// Every source file path of the snapshot: their directories are mirrored (never symlinked)
    /// and their untouched files hard-linked.
    pub source_paths: BTreeSet<String>,
    pub delta: bool,
    /// Why the planner picked this mode when it differs from the request (e.g. `delta`
    /// requested but the imported root snapshot was garbage-collected).
    pub note: Option<String>,
}

impl Materialization {
    /// Every container of `snapshot` (`full` mode); `reference_paths` absent from it were deleted.
    pub fn full(snapshot: Snapshot, reference_paths: &BTreeSet<String>) -> Self {
        let live: BTreeSet<String> = snapshot
            .containers
            .values()
            .map(|c| c.path_meta.clone())
            .collect();
        Self {
            deleted_paths: reference_paths.difference(&live).cloned().collect(),
            source_paths: live,
            snapshot,
            project: None,
            delta: false,
            note: None,
        }
    }
}

/// Whether a run over `snapshot_id` uses delta projection.
pub fn use_delta(
    store: &dyn ObjectStore,
    snapshot_id: &str,
    mode: ProjectionMode,
    has_repo_root: bool,
) -> Result<bool, String> {
    Ok(match mode {
        _ if !has_repo_root => false,
        ProjectionMode::Full => false,
        ProjectionMode::Delta => true,
        ProjectionMode::Auto => {
            store
                .container_count_in_snapshot(snapshot_id)
                .map_err(|e| e.to_string())?
                > FULL_PROJECTION_MAX_CONTAINERS
        }
    })
}

/// Snapshot of the root (imported) ancestor of `commit_id`: what `repo_root` holds on disk.
pub fn root_snapshot_of(store: &dyn ObjectStore, commit_id: &str) -> Option<String> {
    let ancestors = store.ancestors(commit_id).ok()?;
    ancestors.iter().find_map(|a| {
        store
            .get_commit(a)
            .ok()
            .filter(|c| c.parents.is_empty())
            .map(|c| c.snapshot_id)
    })
}

/// Delta plan: containers differing between `disk_snapshot` (what `repo_root` holds) and
/// `snapshot_id` (O(k) via `ObjectStore::changed_containers_between`, else a full-snapshot diff),
/// plus `extra`; `load` materializes the projected snapshot for that seed set. `Ok(None)` when
/// the disk reference snapshot no longer exists (e.g. reclaimed by `gc_sweep`): callers then
/// fall back to a full projection.
pub fn plan_delta(
    store: &dyn ObjectStore,
    disk_snapshot: &str,
    snapshot_id: &str,
    extra: BTreeSet<ContainerId>,
    load: &dyn Fn(&BTreeSet<ContainerId>) -> Result<Snapshot, String>,
) -> Result<Option<Materialization>, String> {
    if !store.has_snapshot(disk_snapshot) {
        return Ok(None);
    }
    let changed = store
        .changed_containers_between(disk_snapshot, snapshot_id)
        .map_err(|e| e.to_string())?;
    let mut seeds = if let Some(changed) = changed {
        changed
    } else {
        let disk = store
            .get_snapshot(disk_snapshot)
            .map_err(|e| e.to_string())?;
        let now = store.get_snapshot(snapshot_id).map_err(|e| e.to_string())?;
        text_changed_containers(&disk, &now)
    };
    seeds.extend(extra);
    let snapshot = load(&seeds)?;
    let project: BTreeSet<ContainerId> = seeds
        .iter()
        .filter(|c| snapshot.containers.contains_key(*c))
        .cloned()
        .collect();
    let projected_paths: BTreeSet<&str> = project
        .iter()
        .filter_map(|c| snapshot.containers.get(c))
        .map(|c| c.path_meta.as_str())
        .collect();
    let mut deleted_paths = BTreeSet::new();
    for (cid, disk_ctr) in store
        .get_containers_in_snapshot(disk_snapshot, &seeds)
        .map_err(|e| e.to_string())?
    {
        let moved_or_gone = snapshot
            .containers
            .get(&cid)
            .is_none_or(|now| now.path_meta != disk_ctr.path_meta);
        if moved_or_gone && !projected_paths.contains(disk_ctr.path_meta.as_str()) {
            deleted_paths.insert(disk_ctr.path_meta);
        }
    }
    let mut source_paths = store
        .container_paths_in_snapshot(snapshot_id)
        .map_err(|e| e.to_string())?;
    source_paths.extend(projected_paths.iter().map(|p| (*p).to_string()));
    Ok(Some(Materialization {
        snapshot,
        project: Some(project),
        deleted_paths,
        source_paths,
        delta: true,
        note: None,
    }))
}

/// Note attached to a full-projection fallback of a requested / automatic delta run.
pub const DELTA_FALLBACK_NOTE: &str = "delta projection unavailable: the imported root snapshot (what repo_root holds) was garbage-collected; projected every container instead";

/// What to run and how long / how much output to allow (all bounds clamped).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TestRunSpec {
    pub command: String,
    pub args: Vec<String>,
    pub timeout_ms: u64,
    pub max_output_bytes: usize,
    /// Extra environment for the command (e.g. the `record_runtime_edges` tracer hook).
    pub env: Vec<(String, String)>,
    /// Working directory relative to the workspace root (`sace.toml` `[tests.<name>].cwd`,
    /// #142); `None` runs at the workspace root.
    pub cwd: Option<String>,
    /// Operator knobs (scaffold caps, timeout ceiling, `RUSTC_WRAPPER`) this run honours.
    pub config: TestRunConfig,
}

impl TestRunSpec {
    /// Build a spec under the environment's [`TestRunConfig::from_env`]: `timeout_ms` is
    /// clamped to `1_000..=300_000` (default `60_000`, or `SACE_RUN_TESTS_DEFAULT_TIMEOUT_MS`)
    /// unless `SACE_RUN_TESTS_MAX_TIMEOUT_MS` raises the ceiling, and `max_output_bytes` to `1_024..=262_144` (default `65_536`).
    pub fn new(
        command: impl Into<String>,
        args: Vec<String>,
        timeout_ms: Option<u64>,
        max_output_bytes: Option<u64>,
    ) -> Self {
        Self::configured(
            TestRunConfig::from_env(),
            command,
            args,
            timeout_ms,
            max_output_bytes,
        )
    }

    /// Build a spec under an explicit `config`: `timeout_ms` is clamped to
    /// `1_000..=config.max_timeout_ms` (itself bounded by [`HARD_MAX_TIMEOUT_MS`]; default
    /// `60_000`, never above the ceiling) and `max_output_bytes` to `1_024..=262_144`.
    #[must_use]
    pub fn configured(
        config: TestRunConfig,
        command: impl Into<String>,
        args: Vec<String>,
        timeout_ms: Option<u64>,
        max_output_bytes: Option<u64>,
    ) -> Self {
        let max_out = max_output_bytes
            .map_or(DEFAULT_MAX_OUTPUT_BYTES, |n| {
                usize::try_from(n).unwrap_or(usize::MAX)
            })
            .clamp(MIN_MAX_OUTPUT_BYTES, MAX_MAX_OUTPUT_BYTES);
        let ceiling = config
            .max_timeout_ms
            .clamp(MIN_TIMEOUT_MS, HARD_MAX_TIMEOUT_MS);
        Self {
            command: command.into(),
            args,
            timeout_ms: timeout_ms
                .unwrap_or(config.default_timeout_ms)
                .clamp(MIN_TIMEOUT_MS, ceiling),
            max_output_bytes: max_out,
            env: Vec::new(),
            cwd: None,
            config,
        }
    }

    /// Build into `dir` (`CARGO_TARGET_DIR`, e.g. a `sace-server` test slot's private target
    /// dir) unless `env` already names a `CARGO_TARGET_DIR` of the caller's own.
    #[must_use]
    pub fn with_default_cargo_target_dir(mut self, dir: &Path) -> Self {
        if !self.env.iter().any(|(k, _)| k == "CARGO_TARGET_DIR") {
            self.env.push((
                "CARGO_TARGET_DIR".to_string(),
                dir.to_string_lossy().into_owned(),
            ));
        }
        self
    }
}

/// Which snapshot to test.
#[derive(Debug, Clone)]
pub enum RunTarget {
    /// An open transaction's overlay, already planned by the caller (it owns the tx).
    Staged { tx_id: u64, plan: Materialization },
    /// A committed snapshot (resolved from a ref or commit id); pinned for the whole run.
    Committed {
        commit: Commit,
        mode: ProjectionMode,
    },
}

/// `run_tests` result (serialized verbatim as the MCP tool result).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct TestRunReport {
    /// Ordered results for the commands that ran in a compound request.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub commands: Option<Vec<CommandRunReport>>,
    pub passed: bool,
    pub exit_code: Option<i32>,
    pub timed_out: bool,
    pub duration_ms: u64,
    pub snapshot_id: String,
    pub tx_id: Option<u64>,
    pub stdout: String,
    pub stderr: String,
    pub truncated: bool,
    /// The workspace the command ran in: an ephemeral scratch dir (already removed), or a Cargo
    /// test slot's stable workspace (kept, and delta-synced again by the slot's next run).
    pub workspace: String,
    /// Stable-workspace runs only ([`PreparedTestRun::with_workspace_slot`]): what syncing the
    /// staged run into the slot's workspace kept, rewrote and removed.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub workspace_sync: Option<SlotSync>,
    /// `full` (every container projected) or `delta` (only changed containers).
    pub projection_mode: String,
    pub files_projected: usize,
    /// Untouched `repo_root` files placed in touched dirs (copied + cloned + hard-linked).
    pub scaffold_files: usize,
    /// Small (<= [`COPY_MAX_BYTES`]) untouched non-source files copied into touched dirs.
    pub copied_files: usize,
    pub copied_bytes: u64,
    /// Untouched SOURCE files and budgeted large files of touched dirs copied as independent
    /// inodes (a copy-on-write clone where the filesystem supports it), never linked.
    pub cloned_files: usize,
    pub cloned_bytes: u64,
    /// Over-budget large files hard-linked to `repo_root` (writes to them are NOT isolated).
    pub hardlinked_files: usize,
    /// Untouched directories materialized as ONE symlink each.
    pub linked_dirs: usize,
    /// Untouched build-output dirs ([`BUILD_OUTPUT_DIRS`]) of touched dirs left out of the
    /// workspace (never linked to `repo_root`) so builds write only inside the sandbox.
    pub isolated_build_dirs: usize,
    /// Files of deleted containers left out of the workspace.
    pub deleted_files: usize,
    /// Time spent materializing the workspace (projection + overlay), excluding the command.
    pub materialize_ms: u64,
    /// Why the projection mode differs from the requested one, if it does.
    pub projection_note: Option<String>,
    /// `impacted_only`: the impacted test names the appended filters selected (absent: the
    /// full command ran).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub impacted_tests: Option<Vec<String>>,
    /// `impacted_only`: how the run was narrowed, or why it ran in full.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub impact_note: Option<String>,
    /// Selection outcome when impact filtering was requested.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub impact_selection: Option<&'static str>,
}

/// Result of a single command in a compound test run.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CommandRunReport {
    pub command: String,
    pub args: Vec<String>,
    pub passed: bool,
    pub exit_code: Option<i32>,
    pub timed_out: bool,
    pub duration_ms: u64,
    pub stdout: String,
    pub stderr: String,
    pub truncated: bool,
}

/// RAII scratch directory: removed unconditionally on drop.
#[derive(Debug)]
pub(crate) struct ScratchDir(PathBuf);

impl Drop for ScratchDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

impl ScratchDir {
    pub(crate) fn path(&self) -> &Path {
        &self.0
    }

    pub(crate) fn create() -> Result<Self, String> {
        Self::create_in(&std::env::temp_dir(), "sace-run-tests")
    }

    /// A fresh, uniquely named directory `<base>/<prefix>-<pid>-<seq>` (canonicalized), removed
    /// with everything in it (never following links) when the guard drops.
    pub(crate) fn create_in(base: &Path, prefix: &str) -> Result<Self, String> {
        for _ in 0..64 {
            let seq = NEXT_RUN.fetch_add(1, Ordering::Relaxed);
            let dir = base.join(format!("{prefix}-{}-{seq}", std::process::id()));
            match fs::create_dir(&dir) {
                Ok(()) => {
                    // Own the path before anything else can fail, then canonicalize (macOS
                    // `/var` -> `/private/var`) so reported paths match the child's `pwd`.
                    let guard = Self(dir);
                    let canon = fs::canonicalize(&guard.0)
                        .map(plain_path)
                        .map_err(|e| format!("canonicalize scratch dir: {e}"))?;
                    let mut guard = guard;
                    guard.0 = canon;
                    return Ok(guard);
                }
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {}
                Err(e) => return Err(format!("create scratch dir {}: {e}", dir.display())),
            }
        }
        Err("could not allocate a unique scratch dir".into())
    }
}

/// RAII GC pin on a committed snapshot for the duration of a run.
struct PinGuard<'a> {
    store: &'a mut dyn ObjectStore,
    pin_id: String,
}

impl Drop for PinGuard<'_> {
    fn drop(&mut self) {
        self.store.unpin(&self.pin_id);
    }
}

impl<'a> PinGuard<'a> {
    fn acquire(store: &'a mut dyn ObjectStore, snapshot_id: &str) -> Result<Self, String> {
        let pin_id = format!(
            "test:{}:{}",
            std::process::id(),
            NEXT_RUN.fetch_add(1, Ordering::Relaxed)
        );
        store
            .pin_snapshot(&pin_id, snapshot_id.to_string())
            .map_err(|e| format!("failed to pin snapshot {snapshot_id}: {e}"))?;
        Ok(Self { store, pin_id })
    }

    fn store(&self) -> &dyn ObjectStore {
        &*self.store
    }
}

#[expect(
    clippy::disallowed_methods,
    reason = "wall-clock read used ONLY for the run_tests timeout and duration telemetry; never \
              feeds engine state, hashes or snapshot ids"
)]
fn wall_clock_now() -> Instant {
    Instant::now()
}

/// A `run_tests` call planned by [`prepare_tests`] (Phase A, under the caller's store / server
/// locks). It owns everything the command needs (the planned snapshot is already read, and a
/// committed snapshot already unpinned), so [`PreparedTestRun::run`] projects, materializes and
/// runs it with NO `ObjectStore` and no lock: `sace-server` drops both repo mutexes in between.
#[derive(Debug, Clone)]
pub struct PreparedTestRun {
    plan: Materialization,
    spec: TestRunSpec,
    batch: Option<CommandBatch>,
    tx_id: Option<u64>,
    repo_root: Option<PathBuf>,
    impact: ImpactRun,
    /// Stable workspace to delta-sync into instead of a fresh ephemeral scratch dir
    /// ([`PreparedTestRun::with_workspace_slot`]).
    workspace_slot: Option<PathBuf>,
    /// `workspace_slot`'s warm state ([`PreparedTestRun::with_warm_workspace_slot`]).
    warm_slot: Option<WarmSlot>,
}

#[derive(Debug, Clone)]
struct CommandBatch {
    commands: Vec<(String, Vec<String>)>,
    fail_fast: bool,
}

impl PreparedTestRun {
    /// Record an `impacted_only` plan's outcome ([`apply_impact_plan`]) on the final report.
    #[must_use]
    pub fn with_impact(mut self, impact: ImpactRun) -> Self {
        self.impact = impact;
        self
    }

    /// Build into `dir` unless the spec names its own `CARGO_TARGET_DIR`
    /// ([`TestRunSpec::with_default_cargo_target_dir`]).
    #[must_use]
    pub fn with_cargo_target_dir(mut self, dir: &Path) -> Self {
        self.spec = self.spec.with_default_cargo_target_dir(dir);
        self
    }

    /// Run in the STABLE workspace `dir` (created if missing) instead of a fresh ephemeral
    /// scratch dir: the run is staged as usual, then delta-synced into `dir`
    /// ([`materialize_slot`]), so absolute paths and unchanged files' mtimes survive across runs
    /// and Cargo's incremental fingerprints stay valid. `dir` must be held exclusively by this
    /// run (`sace-server` keys it by its Cargo test slot) and lie outside `repo_root`.
    #[must_use]
    pub fn with_workspace_slot(mut self, dir: &Path) -> Self {
        self.workspace_slot = Some(dir.to_path_buf());
        self
    }

    /// Phase B: project the plan through `adapter`, materialize the workspace, run the command
    /// (hard timeout, process-group kill) and remove an ephemeral workspace on every exit path.
    pub fn run(self, adapter: &dyn LanguageAdapter) -> Result<TestRunReport, String> {
        let report = execute(
            adapter,
            self.repo_root.as_deref(),
            &self.plan,
            &self.spec,
            self.tx_id,
            self.workspace_slot
                .as_deref()
                .map(|dir| (dir, self.warm_slot.as_ref())),
            self.batch.as_ref(),
        )?;
        Ok(self.impact.finish(report))
    }
}

/// Phase A of `run_tests`: validate `spec` and plan `target` against `store`. A committed
/// snapshot is pinned only while it is read here; the result borrows nothing, so the caller can
/// release every repo lock before [`PreparedTestRun::run`].
pub fn prepare_tests(
    store: &mut dyn ObjectStore,
    repo_root: Option<&Path>,
    target: RunTarget,
    spec: TestRunSpec,
) -> Result<PreparedTestRun, String> {
    let spec = with_local_runner(spec, repo_root);
    if spec.command.trim().is_empty() {
        return Err("run_tests requires a non-empty `command`".into());
    }
    let (plan, tx_id) = match target {
        RunTarget::Staged { tx_id, plan } => (plan, Some(tx_id)),
        RunTarget::Committed { commit, mode } => {
            let pin = PinGuard::acquire(store, &commit.snapshot_id)?;
            let st = pin.store();
            let wants_delta = use_delta(st, &commit.snapshot_id, mode, repo_root.is_some())?;
            let delta = match root_snapshot_of(st, &commit.commit_id) {
                Some(disk) if wants_delta => {
                    plan_delta(st, &disk, &commit.snapshot_id, BTreeSet::new(), &|seeds| {
                        st.get_closure_snapshot(&commit.snapshot_id, seeds)
                            .map_err(|e| e.to_string())
                    })?
                }
                _ => None,
            };
            let plan = if let Some(plan) = delta {
                plan
            } else {
                let snapshot = st
                    .get_snapshot(&commit.snapshot_id)
                    .map_err(|e| e.to_string())?;
                let mut plan =
                    Materialization::full(snapshot, &committed_reference_paths(st, &commit));
                if wants_delta {
                    plan.note = Some(DELTA_FALLBACK_NOTE.to_string());
                }
                plan
            };
            // Every byte the run needs is now owned by `plan`: unpin before the command runs.
            drop(pin);
            (plan, None)
        }
    };
    Ok(PreparedTestRun {
        plan,
        spec,
        batch: None,
        tx_id,
        repo_root: repo_root.map(Path::to_path_buf),
        impact: ImpactRun::default(),
        workspace_slot: None,
        warm_slot: None,
    })
}

/// Run `spec` against `target`, projecting through `adapter` and overlaying the rest of
/// `repo_root` (if any): [`prepare_tests`] then [`PreparedTestRun::run`] in one call.
pub fn run_tests(
    store: &mut dyn ObjectStore,
    adapter: &dyn LanguageAdapter,
    repo_root: Option<&Path>,
    target: RunTarget,
    spec: &TestRunSpec,
) -> Result<TestRunReport, String> {
    prepare_tests(store, repo_root, target, spec.clone())?.run(adapter)
}

fn parse_command_batch(params: &Value) -> Result<Option<CommandBatch>, String> {
    let Some(commands) = params.get("commands") else {
        return Ok(None);
    };
    if ["command", "args", "suite"]
        .iter()
        .any(|key| params.get(key).is_some())
    {
        return Err(
            "`run_tests`: `commands` is exclusive with `command`, `args` and `suite`".into(),
        );
    }
    if params.get("record_runtime_edges").and_then(Value::as_bool) == Some(true) {
        return Err("`run_tests`: `commands` cannot record runtime edges".into());
    }
    let commands = commands
        .as_array()
        .filter(|commands| (1..=16).contains(&commands.len()))
        .ok_or("`run_tests`: `commands` must contain 1 to 16 command arrays")?;
    let commands = commands
        .iter()
        .enumerate()
        .map(|(index, command)| {
            let words = command
                .as_array()
                .and_then(|words| words.iter().map(Value::as_str).collect::<Option<Vec<_>>>());
            let (program, args) = words
                .as_deref()
                .and_then(<[_]>::split_first)
                .filter(|(program, args)| {
                    !program.trim().is_empty()
                        && !program.contains('\0')
                        && args.iter().all(|arg| !arg.contains('\0'))
                })
                .ok_or_else(|| {
                    format!("`run_tests`: `commands` entry {index} must contain a non-empty program and string arguments without NUL")
                })?;
            Ok((
                (*program).to_string(),
                args.iter().map(|arg| (*arg).to_string()).collect(),
            ))
        })
        .collect::<Result<_, String>>()?;
    let fail_fast = params
        .get("fail_fast")
        .map_or(Some(true), Value::as_bool)
        .ok_or("`run_tests`: `fail_fast` must be a boolean")?;
    Ok(Some(CommandBatch {
        commands,
        fail_fast,
    }))
}

impl McpServer {
    /// Phase A of the `run_tests` tool: parse `params`, apply `impacted_only`, resolve the open
    /// tx (`tx_id`) or the committed `ref` / commit id (default `main`) and plan the workspace.
    pub fn prepare_run_tests(
        &self,
        store: &mut dyn ObjectStore,
        adapter: &dyn LanguageAdapter,
        params: &Value,
    ) -> Result<PreparedTestRun, String> {
        let ref_name = str_param(params, "ref").unwrap_or("main");
        let batch = parse_command_batch(params)?;
        let mut command = str_param(params, "command").unwrap_or_default().to_string();
        let tx_id = params.get("tx_id").and_then(Value::as_u64);
        let timeout_ms = params.get("timeout_ms").and_then(Value::as_u64);
        let max_out = params.get("max_output_bytes").and_then(Value::as_u64);
        let mut args = string_list(params, "args")?.unwrap_or_default();
        let mode = ProjectionMode::parse(str_param(params, "projection"))?;
        let impacted_only = params
            .get("impacted_only")
            .and_then(Value::as_bool)
            .unwrap_or(false);
        let suite = match str_param(params, "suite") {
            None => None,
            Some(_) if !command.is_empty() => {
                return Err("`run_tests`: pass `suite` or `command`, not both".into());
            }
            Some(name) => {
                let (resolved, command_words) =
                    match self.resolve_test_suite(store, tx_id, ref_name, name) {
                        Ok(suite) => {
                            let words = suite.command.clone();
                            (Some(suite), words)
                        }
                        Err(error @ crate::repo_config::SuiteError::Unknown { .. })
                            if params["sgp_cargo_suite_fallback"] == true =>
                        {
                            let fallback = crate::sgp::cargo_suite_fallback(name)
                                .ok_or_else(|| error.to_string())?;
                            (None, fallback.into_iter().map(str::to_owned).collect())
                        }
                        Err(error) => return Err(error.to_string()),
                    };
                let mut words = command_words.into_iter();
                command = words.next().unwrap_or_default();
                let mut full: Vec<String> = words.collect();
                full.append(&mut args);
                args = full;
                resolved
            }
        };
        if let Some(first) = batch.as_ref().and_then(|batch| batch.commands.first()) {
            (command, args) = first.clone();
        }
        let mut spec = TestRunSpec::new(command, args, timeout_ms, max_out);
        if let Some(suite) = &suite {
            spec.env.clone_from(&suite.env);
            spec.cwd.clone_from(&suite.cwd);
        }
        let (spec, impact) = if batch.is_some() && impacted_only {
            (
                spec,
                full_run("compound test runs execute each command in full"),
            )
        } else {
            self.impacted_run_spec(store, adapter, tx_id, impacted_only, spec, suite.as_ref())?
        };
        let target = match tx_id {
            Some(tx_id) => RunTarget::Staged {
                tx_id,
                plan: self.plan_staged_run(store, tx_id, mode)?,
            },
            None => RunTarget::Committed {
                commit: Self::resolve_commit(store, ref_name)?,
                mode,
            },
        };
        let mut run = prepare_tests(store, self.repo_root(), target, spec)?.with_impact(impact);
        run.batch = batch;
        Ok(run)
    }

    /// `run_tests(suite: name)` (#142): the `[tests.<name>]` suite of the `sace.toml` the run
    /// targets (the open tx's view, else `ref_name`'s head), overlaid by the repo's `local.toml`.
    fn resolve_test_suite(
        &self,
        store: &dyn ObjectStore,
        tx_id: Option<u64>,
        ref_name: &str,
        name: &str,
    ) -> Result<crate::repo_config::ResolvedSuite, crate::repo_config::SuiteError> {
        use crate::repo_config::snapshot;
        let config = if let Some(tx_id) = tx_id {
            let tx = self
                .commit_engine()
                .active_tx(tx_id)
                .ok_or_else(|| format!("tx not found: {tx_id}"))?;
            snapshot::load_in_tx(store, tx)
        } else {
            let commit = Self::resolve_commit(store, ref_name)?;
            snapshot::load(store, &commit.snapshot_id)
        }
        .map_err(|e| format!("`run_tests(suite)`: {e}"))?
        .unwrap_or_default();
        let local = self.local_config()?;
        // Never the host environment: `config` may be an uncommitted draft (#142 review).
        config.resolve_suite(name, local.as_ref())
    }

    /// Phase A of a lock-free `run_tests` `tools/call` for `session_id` (`sace-server`): plan
    /// the run and deliver the session's stale-contract warnings now, under the caller's locks.
    /// The caller then releases them and calls [`RunTestsCall::finish`].
    pub fn begin_run_tests(
        &mut self,
        store: &mut dyn ObjectStore,
        adapter: &dyn LanguageAdapter,
        session_id: &str,
        params: &Value,
    ) -> RunTestsCall {
        let run = self.prepare_run_tests(store, adapter, params);
        let ref_name = str_param(params, "ref").unwrap_or("main");
        let warnings = Self::head_snapshot_id(store, ref_name)
            .map(|snap_id| {
                self.session_cursor(session_id).on_tool_call_store_for_ref(
                    store,
                    adapter,
                    ref_name,
                    &snap_id,
                    &BTreeSet::new(),
                )
            })
            .unwrap_or_default();
        RunTestsCall { run, warnings }
    }
}

impl RunTestsCall {
    /// Build into `dir` unless the spec names its own `CARGO_TARGET_DIR` (a no-op on a refused
    /// call): `sace-server` gives each concurrent Cargo run its test slot's private target dir.
    #[must_use]
    pub fn with_cargo_target_dir(mut self, dir: &Path) -> Self {
        self.run = self.run.map(|run| run.with_cargo_target_dir(dir));
        self
    }

    /// Run in the stable workspace `dir` ([`PreparedTestRun::with_workspace_slot`]; a no-op on
    /// a refused call): `sace-server` gives each Cargo test slot its own, so repeated Cargo runs
    /// keep the same absolute paths and stay incremental.
    #[must_use]
    pub fn with_workspace_slot(mut self, dir: &Path) -> Self {
        self.run = self.run.map(|run| run.with_workspace_slot(dir));
        self
    }

    /// Phase B: run the prepared command (no store, no lock) and build exactly the
    /// [`ToolResponse`] that [`McpServer::handle`] returns for `run_tests`.
    pub fn finish(self, adapter: &dyn LanguageAdapter) -> ToolResponse {
        let outcome = self.run.and_then(|run| run.run(adapter)).and_then(to_json);
        let (ok, result) = match outcome {
            Ok(result) => (true, result),
            Err(msg) => (false, json!({ "error": msg })),
        };
        ToolResponse {
            ok,
            warnings: self.warnings,
            result,
        }
    }
}

/// A `run_tests` tool call after Phase A ([`McpServer::begin_run_tests`]): the prepared run (or
/// the validation error) plus the caller's piggybacked stale-contract warnings. It holds no store
/// and no server borrow, so [`RunTestsCall::finish`] runs the command with every lock released.
#[derive(Debug)]
pub struct RunTestsCall {
    run: Result<PreparedTestRun, String>,
    warnings: WarningDelivery,
}

/// Container paths a committed snapshot may have deleted relative to the files in `repo_root`:
/// those of its parent commits and of its root (imported) ancestors.
fn committed_reference_paths(store: &dyn ObjectStore, commit: &Commit) -> BTreeSet<String> {
    let mut snaps: BTreeSet<String> = BTreeSet::new();
    for p in &commit.parents {
        if let Ok(c) = store.get_commit(p) {
            snaps.insert(c.snapshot_id);
        }
    }
    if let Ok(ancestors) = store.ancestors(&commit.commit_id) {
        for a in ancestors {
            if let Ok(c) = store.get_commit(&a)
                && c.parents.is_empty()
            {
                snaps.insert(c.snapshot_id);
            }
        }
    }
    let mut out = BTreeSet::new();
    for sid in snaps {
        if let Ok(ctrs) = store.list_containers_in_snapshot(&sid, "") {
            out.extend(ctrs.into_iter().map(|c| c.path_meta));
        }
    }
    out
}

fn execute(
    adapter: &dyn LanguageAdapter,
    repo_root: Option<&Path>,
    plan: &Materialization,
    spec: &TestRunSpec,
    tx_id: Option<u64>,
    workspace_slot: Option<(&Path, Option<&WarmSlot>)>,
    batch: Option<&CommandBatch>,
) -> Result<TestRunReport, String> {
    let started = wall_clock_now();

    // 1. Project the planned containers (banner stripped) through a one-pass member index.
    let idx = MemberIndex::new(&plan.snapshot);
    let all: BTreeSet<ContainerId>;
    let project = if let Some(p) = &plan.project {
        p
    } else {
        all = plan.snapshot.containers.keys().cloned().collect();
        &all
    };
    let mut files: BTreeMap<String, String> = BTreeMap::new();
    for cid in project {
        let proj = idx
            .project(adapter, cid)
            .map_err(|e| format!("project_container({cid}) failed: {e}"))?;
        for (rel, text) in proj.files {
            validate_container_path(&rel).map_err(|e| e.to_string())?;
            files.insert(rel, strip_banner(&text));
        }
    }
    let deleted: BTreeSet<&str> = plan
        .deleted_paths
        .iter()
        .map(String::as_str)
        .filter(|p| !files.contains_key(*p))
        .collect();

    // 2. Sparse overlay of `repo_root` (never written to), then the projected files: into a
    //    test slot's STABLE workspace (applied in place over a warm slot, issue #216, else
    //    staged, then delta-synced, so absolute paths and unchanged files' mtimes survive and
    //    Cargo stays incremental, issue #93), else into a fresh ephemeral scratch dir (also the
    //    fallback when the slot cannot be used).
    let caps = spec.config.scaffold;
    let slotted = workspace_slot
        .map(|(slot, warm)| materialize_slot(slot, repo_root, plan, &files, &deleted, caps, warm));
    let (overlay, ws, scratch, workspace_sync, slot_note) = match slotted {
        Some(Ok(slot)) => (slot.overlay, slot.workspace, None, Some(slot.sync), None),
        other => {
            let slot_note = other.and_then(Result::err).map(|e| {
                format!("workspace slot unavailable ({e}): ran in an ephemeral workspace")
            });
            let scratch = ScratchDir::create()?;
            let ws = scratch.path().to_path_buf();
            let overlay = materialize(
                repo_root,
                plan,
                &files,
                &deleted,
                &ws,
                &BTreeSet::new(),
                Overlay {
                    caps,
                    ..Overlay::default()
                },
            )?;
            (overlay, ws, Some(scratch), None, slot_note)
        }
    };
    let projection_note = match (plan.note.clone(), slot_note) {
        (Some(planned), Some(slot)) => Some(format!("{planned}; {slot}")),
        (planned, slot) => planned.or(slot),
    };
    let materialize_ms = elapsed_ms(started);

    let run_dir = working_directory(&ws, spec.cwd.as_deref())?;
    let (outcome, commands) = match batch {
        Some(batch) => {
            let (summary, commands) = execute_batch(batch, spec, &run_dir, repo_root)?;
            (summary, Some(commands))
        }
        None => (spawn_and_wait(spec, &run_dir, repo_root)?, None),
    };
    let report = TestRunReport {
        commands,
        passed: !outcome.timed_out && outcome.success,
        exit_code: outcome.exit_code,
        timed_out: outcome.timed_out,
        duration_ms: outcome.duration_ms,
        snapshot_id: plan.snapshot.snapshot_id.clone(),
        tx_id,
        stdout: outcome.stdout,
        stderr: outcome.stderr,
        truncated: outcome.truncated,
        workspace: ws.display().to_string(),
        workspace_sync,
        projection_mode: if plan.delta { "delta" } else { "full" }.to_string(),
        files_projected: files.len(),
        scaffold_files: overlay.copied_files
            + overlay.cloned_files
            + overlay.hardlinked_files
            + overlay.reused_files,
        copied_files: overlay.copied_files,
        copied_bytes: overlay.copied_bytes,
        cloned_files: overlay.cloned_files,
        cloned_bytes: overlay.cloned_bytes,
        hardlinked_files: overlay.hardlinked_files,
        linked_dirs: overlay.linked_dirs,
        isolated_build_dirs: overlay.isolated_build_dirs,
        deleted_files: deleted.len(),
        materialize_ms,
        projection_note,
        impacted_tests: None,
        impact_note: None,
        impact_selection: None,
    };
    drop(scratch);
    Ok(report)
}

fn working_directory(workspace: &Path, cwd: Option<&str>) -> Result<PathBuf, String> {
    let Some(cwd) = cwd else {
        return Ok(workspace.to_path_buf());
    };
    let dir = workspace.join(cwd);
    if !dir.is_dir() {
        return Err(format!(
            "run_tests: working directory `{cwd}` does not exist in the workspace"
        ));
    }
    Ok(dir)
}

fn execute_batch(
    batch: &CommandBatch,
    spec: &TestRunSpec,
    run_dir: &Path,
    repo_root: Option<&Path>,
) -> Result<(Outcome, Vec<CommandRunReport>), String> {
    let mut reports = Vec::with_capacity(batch.commands.len());
    for (command, args) in &batch.commands {
        let mut command_spec = spec.clone();
        command_spec.command.clone_from(command);
        command_spec.args.clone_from(args);
        let actual_spec = with_local_runner(command_spec, repo_root);
        let started = wall_clock_now();
        let outcome =
            spawn_and_wait(&actual_spec, run_dir, repo_root).unwrap_or_else(|mut error| {
                let truncated = error.len() > actual_spec.max_output_bytes;
                error.truncate(error.floor_char_boundary(actual_spec.max_output_bytes));
                Outcome {
                    success: false,
                    exit_code: None,
                    timed_out: false,
                    duration_ms: elapsed_ms(started),
                    stdout: String::new(),
                    stderr: error,
                    truncated,
                }
            });
        let passed = outcome.success && !outcome.timed_out;
        reports.push(CommandRunReport {
            command: command.clone(),
            args: args.clone(),
            passed,
            exit_code: outcome.exit_code,
            timed_out: outcome.timed_out,
            duration_ms: outcome.duration_ms,
            stdout: outcome.stdout,
            stderr: outcome.stderr,
            truncated: outcome.truncated,
        });
        if !passed && batch.fail_fast {
            break;
        }
    }

    let summary = reports
        .iter()
        .find(|report| !report.passed)
        .or_else(|| reports.last())
        .ok_or("run_tests: no commands ran")?;
    Ok((
        Outcome {
            success: summary.passed,
            exit_code: summary.exit_code,
            timed_out: reports.iter().any(|report| report.timed_out),
            duration_ms: reports.iter().map(|report| report.duration_ms).sum(),
            stdout: summary.stdout.clone(),
            stderr: summary.stderr.clone(),
            truncated: reports.iter().any(|report| report.truncated),
        },
        reports,
    ))
}

/// Nearest ancestor directory of `rel` (relative to `root`) holding a package manifest, or `""`
/// (the whole repository) when none does.
fn package_root(root: &Path, rel: &str) -> String {
    let mut dir = Path::new(rel).parent();
    while let Some(d) = dir {
        if d.as_os_str().is_empty() {
            break;
        }
        if PACKAGE_MANIFESTS
            .iter()
            .any(|m| root.join(d).join(m).is_file())
        {
            return d.to_string_lossy().replace('\\', "/");
        }
        dir = d.parent();
    }
    String::new()
}

fn elapsed_ms(started: Instant) -> u64 {
    u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX)
}

/// Write `text` to `ws/rel` as a BRAND-NEW file: any pre-existing entry (which can only be a
/// link if a caller ever broke the overlay invariant) is unlinked first, never written through.
fn write_new_file(ws: &Path, rel: &str, text: &str) -> Result<(), String> {
    let dest = ws.join(rel);
    if let Some(parent) = dest.parent() {
        fs::create_dir_all(parent).map_err(|e| format!("mkdir {}: {e}", parent.display()))?;
    }
    if fs::symlink_metadata(&dest).is_ok() {
        fs::remove_file(&dest).map_err(|e| format!("unlink {}: {e}", dest.display()))?;
    }
    let mut f =
        fs::File::create_new(&dest).map_err(|e| format!("write {}: {e}", dest.display()))?;
    f.write_all(text.as_bytes())
        .map_err(|e| format!("write {}: {e}", dest.display()))
}

/// Limit directory traversal and metadata for optional prebuilt output copies.
const PREBUILT_ARTIFACT_MAX_ENTRIES: usize = 4_096;

/// Copy a complete small artifact tree. Count entries and bytes before copying so a large
/// tree is omitted whole. Only real directories and independent regular files are installed.
fn copy_prebuilt_tree(
    src: &Path,
    dst: &Path,
    entries_left: &mut usize,
    max_bytes: u64,
) -> Result<Option<(usize, u64)>, String> {
    *entries_left -= 1;
    let mut dirs = vec![PathBuf::new()];
    let mut index = 0;
    let mut files = Vec::new();
    let mut bytes = 0_u64;
    while let Some(rel) = dirs.get(index).cloned() {
        index += 1;
        let dir = src.join(&rel);
        let children = fs::read_dir(&dir).map_err(|e| format!("readdir {}: {e}", dir.display()))?;
        for entry in children {
            if *entries_left == 0 {
                return Ok(None);
            }
            *entries_left -= 1;
            let entry = entry.map_err(|e| format!("readdir {}: {e}", dir.display()))?;
            let path = entry.path();
            let meta =
                fs::symlink_metadata(&path).map_err(|e| format!("stat {}: {e}", path.display()))?;
            if meta.is_dir() {
                dirs.push(rel.join(entry.file_name()));
            } else if meta.is_file() {
                bytes = bytes.saturating_add(meta.len());
                if bytes > max_bytes {
                    return Ok(None);
                }
                files.push(rel.join(entry.file_name()));
            }
        }
    }
    for dir in dirs {
        let path = dst.join(dir);
        fs::create_dir(&path).map_err(|e| format!("mkdir {}: {e}", path.display()))?;
    }
    for rel in &files {
        let path = src.join(rel);
        fs::copy(&path, dst.join(rel)).map_err(|e| format!("copy {}: {e}", path.display()))?;
    }
    Ok(Some((files.len(), bytes)))
}

/// Sparse overlay builder statistics.
#[derive(Debug, Default)]
struct Overlay {
    copied_files: usize,
    copied_bytes: u64,
    cloned_files: usize,
    cloned_bytes: u64,
    /// Bytes of files above [`COPY_MAX_BYTES`] copied so far (against the large-copy budget).
    large_copied_bytes: u64,
    hardlinked_files: usize,
    linked_dirs: usize,
    isolated_build_dirs: usize,
    /// Untouched files a warm slot already held unchanged: kept, not copied this run.
    reused_files: usize,
    reused_bytes: u64,
    /// Links (untouched dirs, `repo_root` symlinks) a warm slot already held: not relinked.
    reused_links: usize,
    /// Workspace-slot bookkeeping ([`SlotRecorder`]); `None` for an ephemeral workspace.
    slot: Option<SlotRecorder>,
    /// Scaffold caps this run enforces ([`Overlay::admit`]).
    caps: ScaffoldCaps,
    /// Unchanged packages with disk build outputs (delta projection only).
    prebuilt_packages: BTreeSet<String>,
    /// Output trees eligible for a bounded, independent copy after the ordinary overlay.
    prebuilt_dirs: Vec<(PathBuf, PathBuf)>,
    /// Build trees seeded exclusively from tracked Git inputs.
    tracked_build_dirs: BTreeSet<String>,
}

fn is_store_file(name: &str) -> bool {
    name.contains(".sace.db") || name.ends_with(".db-wal") || name.ends_with(".db-shm")
}

impl Overlay {
    /// Mirror `root/rel` into `ws/rel`: touched subdirs recurse, untouched subdirs become ONE
    /// symlink, and build outputs are queued for safe copying or omitted,
    /// untouched files are copied as independent inodes ([`Overlay::place_file`]), and `owned`
    /// paths (projected or deleted by the snapshot) are left for the caller.
    fn walk(
        &mut self,
        root: &Path,
        rel: &str,
        ws: &Path,
        touched: &BTreeSet<String>,
        owned: &BTreeSet<&str>,
        sources: &BTreeSet<&str>,
    ) -> Result<(), String> {
        let dir = root.join(rel);
        let Ok(entries) = fs::read_dir(&dir) else {
            // A touched dir that only exists in the snapshot (new package): nothing to mirror.
            return Ok(());
        };
        let dst_dir = ws.join(rel);
        self.real_dir(&dst_dir, true)?;
        let mut entries: Vec<_> = entries.flatten().collect();
        entries.sort_by_key(fs::DirEntry::file_name);
        let is_composer_pkg = dir.join("composer.json").is_file();
        for ent in entries {
            let name = ent.file_name().to_string_lossy().to_string();
            let child = if rel.is_empty() {
                name.clone()
            } else {
                format!("{rel}/{name}")
            };
            let src = ent.path();
            let dst = ws.join(&child);
            let meta =
                fs::symlink_metadata(&src).map_err(|e| format!("stat {}: {e}", src.display()))?;
            if meta.is_dir() {
                if SKIP_DIRS.contains(&name.as_str()) {
                    continue;
                }
                if self.tracked_build_dirs.contains(&child) {
                    self.isolated_build_dirs += 1;
                    continue;
                }
                if touched.contains(&child) || (is_composer_pkg && name == "bin") {
                    self.walk(root, &child, ws, touched, owned, sources)?;
                } else if BUILD_OUTPUT_DIRS.contains(&name.as_str()) {
                    self.isolated_build_dirs += 1;
                    if self.prebuilt_packages.contains(rel) {
                        self.prebuilt_dirs.push((src, dst));
                    }
                } else if name == "vendor" && src.join("composer").is_dir() {
                    // Composer's `vendor/composer/autoload_*.php` computes `$baseDir = dirname(__DIR__, 2)`
                    // using realpath, so symlinking `vendor/` directly to `repo_root/vendor` makes PHP
                    // autoload `src/` / `app/` from the on-disk checkout instead of the sandbox.
                    // Copy only `autoload.php` + `composer/` (~20 KB) and symlink each vendor package.
                    self.mirror_composer_vendor(&src, &dst)?;
                } else if self.link_entry(&dst, SlotWant::DirLink(src.clone()), || {
                    link_dir(&src, &dst)
                })? {
                    self.linked_dirs += 1;
                }
            } else if meta.file_type().is_symlink() {
                if owned.contains(child.as_str()) {
                    continue;
                }
                if BUILD_OUTPUT_DIRS.contains(&name.as_str()) {
                    // A linked build-output dir (`dist -> ../shared/dist`) would let the command
                    // write outside the sandbox: omit it too.
                    self.isolated_build_dirs += 1;
                } else if !touched.contains(&child)
                    && let Ok(target) = fs::read_link(&src)
                {
                    self.link_entry(&dst, SlotWant::Link(target.clone()), || {
                        link_any(&target, &dst)
                    })?;
                }
            } else if meta.is_file() {
                if owned.contains(child.as_str()) || is_store_file(&name) {
                    continue;
                }
                self.place_file(&src, &dst, &meta, sources.contains(child.as_str()))?;
            }
        }
        Ok(())
    }

    /// Copy complete small output trees after ordinary scaffold files have used their budget. A
    /// warm slot re-copies them every run (they are small), replacing whatever is there.
    fn copy_prebuilt_dirs(&mut self) -> Result<(), String> {
        let scaffold_files =
            self.copied_files + self.cloned_files + self.hardlinked_files + self.reused_files;
        let mut entries_left = self
            .caps
            .max_files
            .saturating_sub(scaffold_files)
            .min(PREBUILT_ARTIFACT_MAX_ENTRIES);
        let mut bytes_left = self
            .caps
            .max_bytes
            .saturating_sub(self.copied_bytes + self.cloned_bytes + self.reused_bytes)
            .min(COPY_MAX_BYTES);
        for (src, dst) in std::mem::take(&mut self.prebuilt_dirs) {
            if entries_left == 0 {
                break;
            }
            if self.warm() && fs::symlink_metadata(&dst).is_ok() {
                remove_entry(&dst)?;
            }
            if let Some((files, bytes)) =
                copy_prebuilt_tree(&src, &dst, &mut entries_left, bytes_left)?
            {
                bytes_left -= bytes;
                self.copied_files += files;
                self.copied_bytes += bytes;
                self.isolated_build_dirs -= 1;
                self.record_slot_entry(&dst, SlotWant::Prebuilt);
            }
        }
        Ok(())
    }

    /// Refuse one more scaffold file of `len` bytes (`0` for a hard link) when placing it would
    /// exceed the run's [`ScaffoldCaps`]: more than `max_files` files, or more than `max_bytes`
    /// copied bytes. The error names the knob that raises the cap.
    fn admit(&self, len: u64) -> Result<(), String> {
        let files =
            self.copied_files + self.cloned_files + self.hardlinked_files + self.reused_files;
        if files >= self.caps.max_files {
            return Err(format!(
                "run_tests scaffold cap exceeded: more than {} untouched repo_root files would be \
                 placed into the workspace (raise SACE_RUN_TESTS_MAX_SCAFFOLD_FILES, or run from \
                 a narrower package)",
                self.caps.max_files
            ));
        }
        let bytes = self
            .copied_bytes
            .saturating_add(self.cloned_bytes)
            .saturating_add(self.reused_bytes);
        if bytes.saturating_add(len) > self.caps.max_bytes {
            return Err(format!(
                "run_tests scaffold cap exceeded: more than {} bytes of untouched repo_root files \
                 would be copied into the workspace (raise SACE_RUN_TESTS_MAX_SCAFFOLD_BYTES)",
                self.caps.max_bytes
            ));
        }
        Ok(())
    }

    /// Place the untouched file `src` (`meta`) of a touched dir at `dst` as an INDEPENDENT
    /// inode: `std::fs::copy` (a copy-on-write clone on APFS / reflink filesystems, so writes by
    /// the test command never reach `repo_root`). Small non-source files count as `copied`,
    /// sources and budgeted large files as `cloned`; only a file above [`COPY_MAX_BYTES`] past
    /// [`LARGE_COPY_BUDGET_BYTES`] is hard-linked (a symlink across devices). A warm slot keeps
    /// the copy (or link) it already holds of an unchanged source as it is (`reused_files`).
    fn place_file(
        &mut self,
        src: &Path,
        dst: &Path,
        meta: &fs::Metadata,
        source: bool,
    ) -> Result<(), String> {
        let len = meta.len();
        let large = len > COPY_MAX_BYTES;
        let link = large && self.large_copied_bytes.saturating_add(len) > LARGE_COPY_BUDGET_BYTES;
        self.admit(if link { 0 } else { len })?;
        let want = SlotWant::Scaffold(FileStamp::of(meta), link);
        let same_bytes =
            || fs::symlink_metadata(dst).is_ok_and(|now| same_file_bytes(src, meta, dst, &now));
        if self.reuse_slot_entry(dst, &want, same_bytes)? {
            if link {
                self.hardlinked_files += 1;
            } else {
                if large {
                    self.large_copied_bytes += len;
                }
                self.reused_files += 1;
                self.reused_bytes += len;
            }
            return Ok(());
        }
        if link {
            if fs::hard_link(src, dst).is_err() {
                // Cross-device (or no hard-link support): a symlink, still 0 bytes.
                link_dir(src, dst)?;
            }
            self.hardlinked_files += 1;
            // Linking changed the source's ctime: stamp it as it is now, or no later warm run
            // could reuse the link.
            let linked = fs::symlink_metadata(src)
                .map_or(want, |now| SlotWant::Scaffold(FileStamp::of(&now), true));
            self.record_slot_entry(dst, linked);
            return Ok(());
        }
        self.copy_file(src, dst, meta)?;
        if large {
            self.large_copied_bytes += len;
        }
        if source || large {
            self.cloned_files += 1;
            self.cloned_bytes += len;
        } else {
            self.copied_files += 1;
            self.copied_bytes += len;
        }
        self.record_slot_entry(dst, want);
        Ok(())
    }

    /// Materialize a Composer `vendor/` directory inside the sandbox so `__DIR__` inside
    /// `vendor/composer/autoload_*.php` resolves to the sandbox root instead of `repo_root`, while
    /// symlinking every vendor package directory (`vendor/<org>`, `vendor/bin`, ...).
    fn mirror_composer_vendor(&mut self, src: &Path, dst: &Path) -> Result<(), String> {
        self.real_dir(dst, false)?;
        let entries = fs::read_dir(src).map_err(|e| format!("readdir {}: {e}", src.display()))?;
        let mut entries: Vec<_> = entries.flatten().collect();
        entries.sort_by_key(fs::DirEntry::file_name);
        for ent in entries {
            let name = ent.file_name().to_string_lossy().to_string();
            let child_src = ent.path();
            let child_dst = dst.join(&name);
            let meta = fs::symlink_metadata(&child_src)
                .map_err(|e| format!("stat {}: {e}", child_src.display()))?;
            if meta.is_dir() && name == "composer" {
                self.copy_dir_tree(&child_src, &child_dst)?;
            } else if meta.is_dir() {
                if self.link_entry(&child_dst, SlotWant::DirLink(child_src.clone()), || {
                    link_dir(&child_src, &child_dst)
                })? {
                    self.linked_dirs += 1;
                }
            } else if meta.file_type().is_symlink() {
                if let Ok(target) = fs::read_link(&child_src) {
                    self.link_entry(&child_dst, SlotWant::Link(target.clone()), || {
                        link_any(&target, &child_dst)
                    })?;
                }
            } else if meta.is_file() {
                self.copy_scaffold(&child_src, &child_dst, &meta)?;
            }
        }
        Ok(())
    }

    /// Recursively copy a small metadata directory (e.g. `vendor/composer/`) into the sandbox.
    fn copy_dir_tree(&mut self, src: &Path, dst: &Path) -> Result<(), String> {
        self.real_dir(dst, false)?;
        let entries = fs::read_dir(src).map_err(|e| format!("readdir {}: {e}", src.display()))?;
        let mut entries: Vec<_> = entries.flatten().collect();
        entries.sort_by_key(fs::DirEntry::file_name);
        for ent in entries {
            let child_src = ent.path();
            let child_dst = dst.join(ent.file_name());
            let meta = fs::symlink_metadata(&child_src)
                .map_err(|e| format!("stat {}: {e}", child_src.display()))?;
            if meta.is_dir() {
                self.copy_dir_tree(&child_src, &child_dst)?;
            } else if meta.is_file() {
                self.copy_scaffold(&child_src, &child_dst, &meta)?;
            } else if meta.file_type().is_symlink()
                && let Ok(target) = fs::read_link(&child_src)
            {
                self.link_entry(&child_dst, SlotWant::Link(target.clone()), || {
                    link_any(&target, &child_dst)
                })?;
            }
        }
        Ok(())
    }
}

#[cfg(unix)]
fn link_any(target: &Path, dst: &Path) -> Result<(), String> {
    sace_host::link_any(target, dst).map_err(|e| format!("link {}: {e}", dst.display()))
}

#[cfg(windows)]
fn link_any(target: &Path, dst: &Path) -> Result<(), String> {
    sace_host::link_any(target, dst).map_err(|e| format!("link {}: {e}", dst.display()))
}

#[cfg(all(test, windows))]
fn junction(target: &Path, dst: &Path) -> Result<(), String> {
    sace_host::junction(target, dst).map_err(|e| e.to_string())
}

#[cfg(not(any(unix, windows)))]
fn link_any(target: &Path, dst: &Path) -> Result<(), String> {
    Err(format!(
        "cannot link {} -> {}: this platform has no symlink support in run_tests",
        dst.display(),
        target.display()
    ))
}

fn link_dir(src: &Path, dst: &Path) -> Result<(), String> {
    let abs = fs::canonicalize(src)
        .map(plain_path)
        .map_err(|e| format!("canonicalize {}: {e}", src.display()))?;
    link_any(&abs, dst)
}

/// Normalize a canonical path before passing it as a child working directory.
fn plain_path(path: PathBuf) -> PathBuf {
    if cfg!(windows) {
        sace_host::plain_path(&path)
    } else {
        path
    }
}

#[cfg(all(test, windows))]
fn strip_verbatim_drive(path: &str) -> Option<&str> {
    sace_host::strip_verbatim_drive(path)
}

struct Outcome {
    success: bool,
    exit_code: Option<i32>,
    timed_out: bool,
    duration_ms: u64,
    stdout: String,
    stderr: String,
    truncated: bool,
}

/// Drain `r` on a named thread into at most `cap` bytes (the rest is read and discarded so the
/// child never blocks on a full pipe). The result arrives on the returned channel at EOF.
fn spawn_reader<R: Read + Send + 'static>(
    mut r: R,
    cap: usize,
    name: &str,
) -> Result<mpsc::Receiver<(Vec<u8>, bool)>, String> {
    let (tx, rx) = mpsc::channel();
    thread::Builder::new()
        .name(format!("sace-run-tests-{name}"))
        .spawn(move || {
            let mut buf = Vec::new();
            let mut truncated = false;
            let mut chunk = [0u8; 8192];
            loop {
                match r.read(&mut chunk) {
                    Ok(0) | Err(_) => break,
                    Ok(n) => {
                        let room = cap.saturating_sub(buf.len());
                        if n > room {
                            truncated = true;
                        }
                        buf.extend_from_slice(&chunk[..n.min(room)]);
                    }
                }
            }
            let _ = tx.send((buf, truncated));
        })
        .map_err(|e| format!("failed to spawn {name} reader thread: {e}"))?;
    Ok(rx)
}

/// `kill` arguments sending SIGKILL to process group `pid`: the POSIX `-s KILL` form, then `--`
/// so the negative group id is never parsed as an option. Ubuntu's `procps-ng` 4.x `kill` does
/// not signal the group for `-KILL -<pid>`, which let timed-out grandchildren survive.
#[cfg(unix)]
fn kill_group_args(pid: u32) -> [String; 4] {
    [
        "-s".to_string(),
        "KILL".to_string(),
        "--".to_string(),
        format!("-{pid}"),
    ]
}

/// Kill the child's whole process group (it is its own group leader), then the child itself.
/// Windows has no process groups here: a still-running child's tree is ended with
/// `taskkill /T /F`, so a timed-out `cargo` never leaves its `rustc` / test grandchildren behind.
fn kill_tree(child: &mut Child) {
    #[cfg(unix)]
    {
        let _ = sace_host::command("kill")
            .args(kill_group_args(child.id()))
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status();
    }
    #[cfg(windows)]
    {
        // An exited child's tree can no longer be walked from its pid; skip the spawn then.
        if matches!(child.try_wait(), Ok(None)) {
            let _ = sace_host::command("taskkill")
                .args(["/T", "/F", "/PID", &child.id().to_string()])
                .stdin(Stdio::null())
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .status();
        }
    }
    let _ = child.kill();
}

fn spawn_and_wait(
    spec: &TestRunSpec,
    ws: &Path,
    repo_root: Option<&Path>,
) -> Result<Outcome, String> {
    // Low CPU priority (`SACE_BUILD_NICE`), so concurrent agents' test builds never starve the
    // interactive machine; `nice` execs in place, so exit codes, output and the process group
    // `kill_tree` signals are unchanged.
    let nice_bin = sace_host::resolve_program(NICE_BIN, None);
    let mut cmd = child_command(
        &spec.command,
        build_niceness(std::env::var("SACE_BUILD_NICE").ok().as_deref()),
        nice_bin.as_deref(),
        ws,
        child_path_var(spec).as_deref(),
    );
    // Never hand the server's own credentials (`SACE_TOKEN` and every other `SACE_*`) or
    // well-known host secrets to a command a `Commit`-role agent chose (#97). Removed before
    // `spec.env` is applied, and a key the caller passed explicitly is kept.
    for key in secret_env_to_scrub(
        std::env::vars_os().map(|(k, _)| k.to_string_lossy().into_owned()),
        spec,
    ) {
        cmd.env_remove(key);
    }
    // Scratch commands can invoke Cargo indirectly. Remove inherited build metadata before
    // applying explicit overrides, while preserving Cargo's network and registry settings.
    let cargo_build_env_is_internal = |key: &str| {
        let key = key.to_ascii_uppercase();
        matches!(
            key.as_str(),
            "CARGO_BIN_NAME"
                | "CARGO_BUILD_BUILD_DIR"
                | "CARGO_BUILD_JOBS"
                | "CARGO_BUILD_RUSTC_WRAPPER"
                | "CARGO_BUILD_TARGET_DIR"
                | "CARGO_CRATE_NAME"
                | "CARGO_ENCODED_RUSTFLAGS"
                | "CARGO_MAKEFLAGS"
                | "CARGO_MANIFEST_DIR"
                | "CARGO_MANIFEST_PATH"
                | "CARGO_PRIMARY_PACKAGE"
                | "CARGO_TARGET_DIR"
        ) || [
            "CARGO_BIN_EXE_",
            "CARGO_CFG_",
            "CARGO_FEATURE_",
            "CARGO_PKG_",
        ]
        .iter()
        .any(|prefix| key.starts_with(prefix))
    };
    for (key, _) in std::env::vars_os() {
        if cargo_build_env_is_internal(&key.to_string_lossy()) {
            cmd.env_remove(key);
        }
    }
    cmd.args(child_args(spec, repo_root))
        .current_dir(ws)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        // Keep Python from writing `__pycache__` into symlinked untouched repo directories.
        .env("PYTHONDONTWRITEBYTECODE", "1")
        .envs(spec.env.iter().map(|(k, v)| (k, v)));
    cmd.env("CARGO_TARGET_DIR", cargo_target_dir(spec, repo_root));
    // Bounded cargo parallelism (applied after the scrub, which also drops an inherited value).
    cmd.env(
        "CARGO_BUILD_JOBS",
        cargo_build_jobs(
            spec_env_value(spec, "CARGO_BUILD_JOBS"),
            std::env::var("CARGO_BUILD_JOBS").ok().as_deref(),
            std::env::var("SACE_CARGO_JOBS").ok().as_deref(),
            thread::available_parallelism().map_or(1, std::num::NonZeroUsize::get),
        ),
    );
    // Opt-in fast Rust dev builds (`SACE_RS_FAST_LINK`, `SACE_RS_CODEGEN_BACKEND`).
    if let Some(flags) = fast_rust_flags(
        std::env::var("SACE_RS_FAST_LINK").ok().as_deref(),
        std::env::var("SACE_RS_CODEGEN_BACKEND").ok().as_deref(),
        std::env::var("RUSTFLAGS").ok().as_deref(),
    ) {
        cmd.env("RUSTFLAGS", flags);
    }
    // Opt-in compiler cache (`SACE_RUSTC_WRAPPER`, e.g. `sccache`), else the server's own
    // `RUSTC_WRAPPER` / `CARGO_BUILD_RUSTC_WRAPPER` passes through (the build-environment scrub
    // drops the latter, so it is re-exported). Never resolved against the workspace (absolute or PATH only).
    match rustc_wrapper_action(
        &spec.config.rustc_wrapper,
        spec_env_value(spec, "RUSTC_WRAPPER"),
        std::env::var("RUSTC_WRAPPER").ok().as_deref(),
        std::env::var("CARGO_BUILD_RUSTC_WRAPPER").ok().as_deref(),
    ) {
        WrapperAction::Keep => {}
        WrapperAction::Set(wrapper) => {
            cmd.env("RUSTC_WRAPPER", wrapper);
        }
        WrapperAction::Remove => {
            cmd.env_remove("RUSTC_WRAPPER");
        }
    }
    // Go's GOPATH / module cache / build cache: inherited locations are kept, but never one
    // inside repo_root (redirected to a per-repo dir outside it).
    for (key, dir) in go_env_overrides(spec, repo_root, &|k| std::env::var_os(k)) {
        cmd.env(key, dir);
    }
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt as _;
        cmd.process_group(0);
    }

    let started = wall_clock_now();
    let mut child = cmd
        .spawn()
        .map_err(|e| format!("failed to spawn `{}`: {e}", spec.command))?;
    let readers = match (child.stdout.take(), child.stderr.take()) {
        (Some(out), Some(err)) => spawn_reader(out, spec.max_output_bytes, "stdout")
            .and_then(|o| spawn_reader(err, spec.max_output_bytes, "stderr").map(|e| (o, e))),
        _ => Err("child stdio pipes unavailable".to_string()),
    };
    let (out_rx, err_rx) = match readers {
        Ok(r) => r,
        Err(e) => {
            kill_tree(&mut child);
            let _ = child.wait();
            return Err(e);
        }
    };

    let timeout = Duration::from_millis(spec.timeout_ms);
    let mut timed_out = false;
    let status = loop {
        match child.try_wait() {
            Ok(Some(status)) => break Some(status),
            Ok(None) => {}
            Err(e) => {
                kill_tree(&mut child);
                let _ = child.wait();
                return Err(format!("failed to wait for `{}`: {e}", spec.command));
            }
        }
        if started.elapsed() >= timeout {
            timed_out = true;
            kill_tree(&mut child);
            break child.wait().ok();
        }
        thread::sleep(Duration::from_millis(5));
    };
    // Reap any background grandchildren still holding the pipes, then collect bounded output.
    kill_tree(&mut child);
    let duration_ms = u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX);
    let (stdout, out_trunc) = out_rx
        .recv_timeout(READER_GRACE)
        .unwrap_or_else(|_| (Vec::new(), true));
    let (stderr, err_trunc) = err_rx
        .recv_timeout(READER_GRACE)
        .unwrap_or_else(|_| (Vec::new(), true));
    Ok(Outcome {
        success: status.is_some_and(|s| s.success()),
        exit_code: if timed_out {
            None
        } else {
            status.and_then(|s| s.code())
        },
        timed_out,
        duration_ms,
        stdout: String::from_utf8_lossy(&stdout).into_owned(),
        stderr: String::from_utf8_lossy(&stderr).into_owned(),
        truncated: out_trunc || err_trunc,
    })
}

/// The `inherited` variable names to remove from a `run_tests` child: every secret
/// ([`is_secret_env_key`]) that `spec.env` does not set explicitly.
fn secret_env_to_scrub(
    inherited: impl IntoIterator<Item = String>,
    spec: &TestRunSpec,
) -> Vec<String> {
    inherited
        .into_iter()
        .filter(|key| is_secret_env_key(key) && !spec.env.iter().any(|(k, _)| k == key))
        .collect()
}

/// Whether an inherited variable named `key` is a secret a `run_tests` child must not see:
/// any `SACE_*` (`SACE_TOKEN`, `SACE_ADMIN_TOKEN`, `SACE_SESSION_KEY`, operator knobs) or one of
/// [`SECRET_ENV_KEYS`]. Case-insensitive, as Windows environment names are.
fn is_secret_env_key(key: &str) -> bool {
    let upper = key.to_ascii_uppercase();
    upper.starts_with("SACE_")
        || upper == "CARGO_REGISTRY_TOKEN"
        || (upper.starts_with("CARGO_REGISTRIES_") && upper.ends_with("_TOKEN"))
        || SECRET_ENV_KEYS.contains(&upper.as_str())
}

/// Well-known host credentials a `run_tests` child never inherits (besides every `SACE_*`).
const SECRET_ENV_KEYS: &[&str] = &[
    "GITHUB_TOKEN",
    "GH_TOKEN",
    "GH_ENTERPRISE_TOKEN",
    "GITHUB_ENTERPRISE_TOKEN",
    "ANTHROPIC_API_KEY",
    "ANTHROPIC_AUTH_TOKEN",
    "OPENAI_API_KEY",
    "AWS_SECRET_ACCESS_KEY",
    "AWS_SESSION_TOKEN",
];

/// Mutable build-output / tool-cache directory names (`cargo`, `tsc`, bundlers, Next / Nuxt,
/// Turborepo, Parcel, coverage reporters, `CPython`, `pytest`, the Nx cache, Gradle's project
/// cache, `SwiftPM` / Xcode build products, test-result reporters). In a mirrored directory,
/// a build-output tree is isolated from `repo_root`. Committed regular inputs below these
/// directories are copied from Git. Delta mode can also seed a small independent copy of an
/// output tree in an unchanged package when that tree has no committed inputs.
pub const BUILD_OUTPUT_DIRS: &[&str] = &[
    "target",
    "dist",
    "build",
    "out",
    ".next",
    ".nuxt",
    ".turbo",
    ".parcel-cache",
    "coverage",
    "__pycache__",
    ".pytest_cache",
    ".nx",
    ".gradle",
    ".build",
    ".lake",
    "DerivedData",
    "test-results",
];

/// Persistent `CARGO_TARGET_DIR` every `run_tests` command builds into (unless its spec names a
/// safe one of its own): never inside `repo_root` (nor the ephemeral workspace, so repeated runs
/// stay incremental).
///
/// - `SACE_CARGO_TARGET_DIR` (opt-in WARM dir, shared verbatim across processes and restarts;
///   Cargo's own build-directory lock serializes concurrent builds into it), then the legacy
///   `SACE_TEST_TARGET_DIR`, each used only when [`warm_cargo_target_dir`] accepts it (absolute,
///   no `..`, outside `repo_root`);
/// - else the per-repo, per-process default [`per_process_target_dir`] under the system temp dir,
///   scoped by PID so concurrent `sace-mcp` processes never overwrite each other's test binaries.
#[must_use]
pub fn isolated_cargo_target_dir(repo_root: Option<&Path>) -> PathBuf {
    warm_cargo_target_dir(
        std::env::var_os("SACE_CARGO_TARGET_DIR").as_deref(),
        repo_root,
    )
    .or_else(|| {
        warm_cargo_target_dir(
            std::env::var_os("SACE_TEST_TARGET_DIR").as_deref(),
            repo_root,
        )
    })
    .unwrap_or_else(|| per_process_target_dir(repo_root, std::process::id()))
}

/// The `CARGO_TARGET_DIR` a run of `spec` builds into: the spec's own (its last non-empty
/// `CARGO_TARGET_DIR` env entry, e.g. a `sace-server` test slot's private dir) when it names one
/// that [`target_dir_outside_repo`] accepts, else [`isolated_cargo_target_dir`] (the warm
/// `SACE_CARGO_TARGET_DIR` when configured). A spec dir inside `repo_root` (or relative, or with
/// `..`) is ignored, so no `run_tests` build ever writes into the real repository.
#[must_use]
pub fn cargo_target_dir(spec: &TestRunSpec, repo_root: Option<&Path>) -> PathBuf {
    spec.env
        .iter()
        .rev()
        .find(|(k, v)| k == "CARGO_TARGET_DIR" && !v.is_empty())
        .map(|(_, v)| PathBuf::from(v))
        .filter(|dir| target_dir_outside_repo(dir, repo_root))
        .unwrap_or_else(|| isolated_cargo_target_dir(repo_root))
}

/// The arguments a `run_tests` child of `spec` runs with: `spec.args`, except that a `SwiftPM`
/// build (`swift build` / `swift test` / `swift run`, or `swift-build` / `swift-test` /
/// `swift-run`) without the caller's own `--scratch-path` / `--build-path` gets
/// `--scratch-path <`[`isolated_swift_scratch_dir`]`>` right after its subcommand, so it never
/// reads or writes `repo_root`'s `.build/` (which the sandbox omits, see [`BUILD_OUTPUT_DIRS`]).
fn child_args(spec: &TestRunSpec, repo_root: Option<&Path>) -> Vec<String> {
    let mut args = spec.args.clone();
    let at = match exe_name(&spec.command) {
        "swift"
            if args
                .first()
                .is_some_and(|a| matches!(a.as_str(), "build" | "test" | "run")) =>
        {
            1
        }
        "swift-build" | "swift-test" | "swift-run" => 0,
        _ => return args,
    };
    let explicit = args.iter().any(|a| {
        matches!(a.as_str(), "--scratch-path" | "--build-path")
            || a.starts_with("--scratch-path=")
            || a.starts_with("--build-path=")
    });
    if explicit {
        return args;
    }
    let package = (0..args.len())
        .find_map(|i| flag_value(&args, i, &["--package-path"]))
        .map_or("", |(path, _)| path);
    let dir = isolated_swift_scratch_dir(repo_root, package);
    args.insert(at, dir.to_string_lossy().into_owned());
    args.insert(at, "--scratch-path".to_string());
    args
}

/// Persistent per-repo, per-package, per-process `SwiftPM` scratch directory (the `.build/`
/// replacement, `--scratch-path`) every `run_tests` `swift build` / `swift test` / `swift run`
/// builds into: under the system temp dir, never inside `repo_root` (nor the ephemeral workspace,
/// so repeated runs stay incremental) and scoped like [`isolated_cargo_target_dir`] by repo and
/// PID, plus the `--package-path` it builds (`""`: the workspace root).
#[must_use]
pub fn isolated_swift_scratch_dir(repo_root: Option<&Path>, package_path: &str) -> PathBuf {
    let repo = repo_root.map_or_else(
        || "no-repo-root".to_string(),
        |r| r.to_string_lossy().to_string(),
    );
    let hash = sace_model::sha256_hex(format!("{repo}\0{package_path}").as_bytes());
    std::env::temp_dir().join("sace-test-swift").join(format!(
        "{}-p{}",
        &hash[..16],
        std::process::id()
    ))
}

/// Go's writable directories (`GOPATH` incl. `pkg/mod`, the module cache, the build cache).
const GO_CACHE_VARS: [&str; 3] = ["GOPATH", "GOMODCACHE", "GOCACHE"];

/// Persistent per-repo directory a `run_tests` child uses for Go variable `key` (one of
/// [`GO_CACHE_VARS`]) when the inherited location lies inside `repo_root`: under the system temp
/// dir, shared across processes (Go's caches are safe for concurrent use), so repeated runs stay
/// incremental and no `go` command ever writes into the real repository.
#[must_use]
pub fn isolated_go_dir(repo_root: Option<&Path>, key: &str) -> PathBuf {
    let repo = repo_root.map_or_else(
        || "no-repo-root".to_string(),
        |r| r.to_string_lossy().to_string(),
    );
    let hash = sace_model::sha256_hex(repo.as_bytes());
    std::env::temp_dir()
        .join("sace-test-go")
        .join(&hash[..16])
        .join(key.to_ascii_lowercase())
}

/// Whether `path` lies inside `root`: lexically, or after resolving symlinks of its nearest
/// existing ancestor. A relative path counts as inside (it would resolve against the sandbox,
/// whose untouched directories are symlinks into `root`).
fn path_inside(path: &Path, root: &Path) -> bool {
    if path.is_relative() || path.starts_with(root) {
        return true;
    }
    let Ok(real_root) = fs::canonicalize(root) else {
        return false;
    };
    path.ancestors()
        .find_map(|a| fs::canonicalize(a).ok())
        .is_some_and(|real| real.starts_with(&real_root))
}

/// `GOPATH` / `GOMODCACHE` / `GOCACHE` overrides for a `run_tests` child of `spec` (applied to
/// EVERY command, since `sh -c`, `make` and scripts spawn `go` too). A variable the spec sets
/// itself is never touched; an inherited (`inherited`) location OUTSIDE `repo_root` is preserved
/// as is (no override), so the user's module and build caches stay shared and warm. Only a
/// location Go would write INSIDE `repo_root` (an explicit value, or the default derived from
/// `HOME` / `XDG_CACHE_HOME` / `GOPATH` when unset) is redirected to [`isolated_go_dir`].
fn go_env_overrides(
    spec: &TestRunSpec,
    repo_root: Option<&Path>,
    inherited: &dyn Fn(&str) -> Option<std::ffi::OsString>,
) -> Vec<(&'static str, PathBuf)> {
    let Some(root) = repo_root else {
        return Vec::new();
    };
    let value = |key: &str| {
        spec_env_value(spec, key)
            .map(std::ffi::OsString::from)
            .or_else(|| inherited(key).filter(|v| !v.is_empty()))
    };
    let mut overrides = Vec::new();
    for key in GO_CACHE_VARS {
        if spec_env_value(spec, key).is_some() {
            continue;
        }
        let dirs: Vec<PathBuf> = match value(key) {
            Some(v) if key == "GOCACHE" && v == "off" => Vec::new(),
            Some(v) => std::env::split_paths(&v).collect(),
            None => {
                let default_base = match key {
                    "GOCACHE" => value("XDG_CACHE_HOME").or_else(|| value("HOME")),
                    "GOMODCACHE" => value("GOPATH").or_else(|| value("HOME")),
                    _ => value("HOME"),
                };
                default_base
                    .and_then(|v| std::env::split_paths(&v).next())
                    .into_iter()
                    .collect()
            }
        };
        if dirs.iter().any(|d| path_inside(d, root)) {
            overrides.push((key, isolated_go_dir(Some(root), key)));
        }
    }
    overrides
}

/// The last non-empty value `spec.env` sets for `key`.
fn spec_env_value<'a>(spec: &'a TestRunSpec, key: &str) -> Option<&'a str> {
    spec.env
        .iter()
        .rev()
        .find(|(k, v)| k == key && !v.trim().is_empty())
        .map(|(_, v)| v.as_str())
}

/// `CARGO_BUILD_JOBS` for a `run_tests` child: the spec's own value, else the server's inherited
/// one (both kept verbatim: an explicit caller choice is never overridden), else a positive
/// `SACE_CARGO_JOBS`, else a third of the cores clamped to `2..=6`, so several agents' concurrent
/// cargo builds do not each spawn one `rustc` per core.
fn cargo_build_jobs(
    from_spec: Option<&str>,
    inherited: Option<&str>,
    sace_jobs: Option<&str>,
    cores: usize,
) -> String {
    let set = |v: &&str| !v.trim().is_empty();
    if let Some(explicit) = from_spec.filter(set).or(inherited.filter(set)) {
        return explicit.to_string();
    }
    sace_jobs
        .and_then(|v| v.trim().parse::<usize>().ok())
        .filter(|n| *n > 0)
        .unwrap_or_else(|| (cores / 3).clamp(2, 6))
        .to_string()
}

/// The `nice` binary `run_tests` children are started through.
const NICE_BIN: &str = "nice";

/// Niceness of `run_tests` children from `SACE_BUILD_NICE`: unset, empty or unparsable means 10,
/// `0` (or negative) disables it, larger values are capped at 19. Only `nice`: never a quality-of-service
/// / background policy, so Apple Silicon keeps the work on performance cores.
fn build_niceness(raw: Option<&str>) -> Option<u8> {
    let n = raw
        .map(str::trim)
        .filter(|v| !v.is_empty())
        .and_then(|v| v.parse::<i64>().ok())
        .unwrap_or(10);
    u8::try_from(n.clamp(0, 19)).ok().filter(|n| *n > 0)
}

/// The `PATH` the child resolves its command with: the spec's own, else the server's.
pub(super) fn child_path_var(spec: &TestRunSpec) -> Option<std::ffi::OsString> {
    spec_env_value(spec, "PATH")
        .map(std::ffi::OsString::from)
        .or_else(|| std::env::var_os("PATH"))
}

/// Whether `program` names an existing file: a path (relative ones against `cwd`), or a bare
/// name found in one of `path_var`'s directories.
pub(super) fn program_resolves(
    program: &str,
    cwd: &Path,
    path_var: Option<&std::ffi::OsStr>,
) -> bool {
    if program.is_empty() {
        return false;
    }
    if program.contains('/') {
        return cwd.join(program).is_file();
    }
    path_var.is_some_and(|dirs| std::env::split_paths(dirs).any(|d| d.join(program).is_file()))
}

/// The child `Command` for `program`: through `nice -n <niceness>` when a niceness is given,
/// `nice_bin` was found on the host PATH and `program` resolves. A missing command still
/// fails to spawn with its own error.
fn child_command(
    program: &str,
    niceness: Option<u8>,
    nice_bin: Option<&Path>,
    cwd: &Path,
    path_var: Option<&std::ffi::OsStr>,
) -> Command {
    let nice_bin = nice_bin.and_then(|path| std::path::absolute(path).ok());
    match (niceness, nice_bin) {
        (Some(n), Some(nice_bin)) if cfg!(unix) && program_resolves(program, cwd, path_var) => {
            let mut cmd = sace_host::command(nice_bin);
            cmd.arg("-n").arg(n.to_string()).arg(program);
            cmd
        }
        #[cfg(windows)]
        _ => sace_host::command(
            pathext_program(
                program,
                cwd,
                path_var,
                std::env::var("PATHEXT").ok().as_deref(),
            )
            .unwrap_or_else(|| PathBuf::from(program)),
        ),
        #[cfg(not(windows))]
        _ => sace_host::command(program),
    }
}

/// Resolve a Windows command on the child PATH, or against its cwd for explicit paths.
#[cfg(windows)]
fn pathext_program(
    program: &str,
    cwd: &Path,
    path_var: Option<&std::ffi::OsStr>,
    pathext: Option<&str>,
) -> Option<PathBuf> {
    let project = program
        .contains(['/', '\\'])
        .then(|| sace_host::ProjectBins::only(cwd));
    sace_host::find_program(program, project, path_var, pathext, true, Path::is_file)
        .map(|path| sace_host::plain_path(&path))
}

/// Outcome of planning `run_tests(impacted_only: true)`: copied into the
/// [`TestRunReport`] (`impacted_tests`, `impact_note`) by [`ImpactRun::finish`].
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ImpactRun {
    /// Impacted test names the appended filters select (`None`: the full command ran).
    pub tests: Option<Vec<String>>,
    /// Why the run was narrowed, or why it was NOT (fallback, unknown runner, no tests).
    pub note: Option<String>,
}

impl ImpactRun {
    /// Record this plan's outcome on `report`.
    pub fn finish(self, mut report: TestRunReport) -> TestRunReport {
        report.impact_selection = self.note.as_ref().map(|_| {
            if self.tests.is_some() {
                "narrowed"
            } else {
                "full_run"
            }
        });
        report.impacted_tests = self.tests;
        report.impact_note = self.note;
        report
    }
}

/// `RUSTFLAGS` for opt-in fast Rust dev builds in `run_tests`, or `None` (leave the environment
/// untouched) when neither knob is set. OFF by default, so stable toolchains never break.
///
/// Set on the SERVER process (every `run_tests` command, also `sh -c "cargo test"`, inherits
/// the result; `existing` is the server's own `RUSTFLAGS`, kept first):
/// - `SACE_RS_FAST_LINK=lld | mold | wild`: link with that linker (`-C link-arg=-fuse-ld=lld` /
///   `-fuse-ld=mold`, `-C link-arg=--ld-path=wild`). The linker must be installed (`lld` on
///   macOS: `brew install lld`, providing `ld64.lld`). Other values are ignored.
/// - `SACE_RS_CODEGEN_BACKEND=cranelift`: `-Zcodegen-backend=cranelift` (NIGHTLY only: needs
///   `rustup component add rustc-codegen-cranelift-preview --toolchain nightly` and a nightly
///   `cargo +nightly test` command). Other values are ignored.
///
/// A non-empty `RUSTFLAGS` overrides `[build] rustflags` from `.cargo/config.toml` (this repo
/// sets none), and changing it rebuilds the per-process `CARGO_TARGET_DIR` once.
pub fn fast_rust_flags(
    fast_link: Option<&str>,
    codegen_backend: Option<&str>,
    existing: Option<&str>,
) -> Option<String> {
    let mut flags: Vec<&str> = Vec::new();
    match fast_link.map(str::trim) {
        Some("lld") => flags.push("-C link-arg=-fuse-ld=lld"),
        Some("mold") => flags.push("-C link-arg=-fuse-ld=mold"),
        Some("wild") => flags.push("-C link-arg=--ld-path=wild"),
        _ => {}
    }
    if codegen_backend.map(str::trim) == Some("cranelift") {
        flags.push("-Zcodegen-backend=cranelift");
    }
    if flags.is_empty() {
        return None;
    }
    let mut out: Vec<&str> = existing
        .map(str::trim)
        .filter(|e| !e.is_empty())
        .into_iter()
        .collect();
    out.extend(flags);
    Some(out.join(" "))
}

// Unix only: process groups and `kill` exist only there.
#[cfg(all(test, unix))]
mod tests {
    use super::{ScratchDir, TestRunSpec, spawn_and_wait};
    use std::process::Stdio;
    use std::time::Duration;

    fn run_batch(params: &serde_json::Value) -> Result<super::TestRunReport, String> {
        let (mut store, _) =
            sace_engine::MemoryStore::init_with_root(sace_model::Snapshot::default(), "main");
        let server = crate::McpServer::new(0, 0);
        let adapter = sace_adapter_text::TextAdapter::new();
        server
            .prepare_run_tests(&mut store, &adapter, params)?
            .run(&adapter)
    }

    #[test]
    fn compound_commands_share_the_projected_workspace() {
        let report = run_batch(&serde_json::json!({
            "commands": [["sh", "-c", "printf shared > marker"], ["cat", "marker"]],
        }))
        .unwrap();
        assert!(report.passed);
        assert_eq!(report.exit_code, Some(0));
        let value = serde_json::to_value(report).unwrap();
        let commands = value["commands"].as_array().unwrap();
        assert_eq!(commands.len(), 2);
        assert_eq!(commands[1]["stdout"], "shared");
    }

    #[test]
    fn compound_commands_stop_on_first_failure_by_default() {
        let report = run_batch(&serde_json::json!({
            "commands": [["sh", "-c", "exit 7"], ["echo", "skipped"]],
        }))
        .unwrap();
        assert!(!report.passed);
        assert_eq!(report.exit_code, Some(7));
        let value = serde_json::to_value(report).unwrap();
        assert_eq!(value["commands"].as_array().unwrap().len(), 1);
    }

    #[test]
    fn compound_commands_can_continue_after_failure() {
        let report = run_batch(&serde_json::json!({
            "commands": [["sh", "-c", "exit 7"], ["echo", "ran"]],
            "fail_fast": false,
        }))
        .unwrap();
        assert!(!report.passed);
        assert_eq!(report.exit_code, Some(7));
        let value = serde_json::to_value(report).unwrap();
        assert_eq!(value["commands"][1]["stdout"], "ran\n");
    }

    #[test]
    fn compound_commands_reject_invalid_or_conflicting_input() {
        use serde_json::json;

        for input in [
            json!({"commands": []}),
            json!({"commands": [[]]}),
            json!({"commands": [[" "]]}),
            json!({"commands": [["echo", 5]]}),
            json!({"commands": vec![vec!["echo"]; 17]}),
            json!({"commands": [["echo"]], "command": "echo"}),
            json!({"commands": [["echo"]], "suite": "unit"}),
            json!({"commands": [["echo"]], "args": ["extra"]}),
            json!({"commands": [["echo"]], "fail_fast": "false"}),
        ] {
            let error = run_batch(&input).unwrap_err();
            assert!(
                error.contains("`commands`") || error.contains("`fail_fast`"),
                "{input}: {error}"
            );
        }
    }

    #[test]
    fn kill_group_args_use_the_posix_signal_name_and_end_of_options() {
        assert_eq!(
            super::kill_group_args(4242),
            ["-s", "KILL", "--", "-4242"].map(String::from)
        );
    }

    /// `true` while `pid` still exists (a zombie counts until its new parent reaps it).
    fn pid_alive(pid: &str) -> bool {
        sace_host::command("kill")
            .args(["-0", pid])
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status()
            .is_ok_and(|s| s.success())
    }

    #[test]
    fn timeout_kills_the_whole_process_group_including_background_grandchildren() {
        let dir = ScratchDir::create().unwrap();
        let pid_file = dir.path().join("grandchild.pid");
        // The background `sleep` is a grandchild in the child's process group holding both pipes.
        let script = format!("sleep 30 & echo $! > '{}'; wait", pid_file.display());
        let spec = TestRunSpec {
            command: "sh".to_string(),
            args: vec!["-c".to_string(), script],
            timeout_ms: 500,
            max_output_bytes: 4096,
            env: Vec::new(),
            cwd: None,
            config: super::TestRunConfig::default(),
        };
        let outcome = spawn_and_wait(&spec, dir.path(), None).unwrap();
        assert!(outcome.timed_out);
        assert!(!outcome.success);
        assert_eq!(outcome.exit_code, None);
        assert!(
            !outcome.truncated,
            "readers hit EOF only once every holder of the pipes (the grandchild) is dead"
        );
        let pid = std::fs::read_to_string(&pid_file)
            .unwrap()
            .trim()
            .to_string();
        assert!(!pid.is_empty());
        let mut alive = pid_alive(&pid);
        for _ in 0..100 {
            if !alive {
                break;
            }
            std::thread::sleep(Duration::from_millis(20));
            alive = pid_alive(&pid);
        }
        assert!(!alive, "grandchild {pid} survived the run_tests timeout");
    }
}

#[cfg(all(test, windows))]
mod windows_kill_tests {
    use super::{ScratchDir, TestRunSpec, spawn_and_wait};
    use std::process::{Command, Stdio};
    use std::time::Duration;

    /// `true` while `pid` is listed by `tasklist`.
    fn pid_alive(pid: &str) -> bool {
        sace_host::command("tasklist")
            .args(["/FI", &format!("PID eq {pid}"), "/FO", "CSV", "/NH"])
            .stderr(Stdio::null())
            .output()
            .is_ok_and(|o| String::from_utf8_lossy(&o.stdout).contains(&format!("\"{pid}\"")))
    }

    #[test]
    fn timeout_kills_the_whole_process_tree_including_grandchildren() {
        let dir = ScratchDir::create().unwrap();
        let pid_file = dir.path().join("grandchild.pid");
        // `ping` is a grandchild that inherits the child's stdio pipes, like the Unix test's
        // background `sleep`.
        let script = format!(
            "$p = Start-Process -FilePath ping.exe -ArgumentList '-n','60','127.0.0.1' \
             -PassThru -NoNewWindow; Set-Content -LiteralPath '{}' -Value $p.Id; \
             Wait-Process -Id $p.Id",
            pid_file.display()
        );
        let spec = TestRunSpec {
            command: "powershell".to_string(),
            args: vec!["-NoProfile".to_string(), "-Command".to_string(), script],
            timeout_ms: 8_000,
            max_output_bytes: 4096,
            env: Vec::new(),
            cwd: None,
            config: super::TestRunConfig::default(),
        };
        let outcome = spawn_and_wait(&spec, dir.path(), None).unwrap();
        assert!(outcome.timed_out, "{}", outcome.stderr);
        assert!(!outcome.success);
        assert_eq!(outcome.exit_code, None);
        assert!(
            !outcome.truncated,
            "readers hit EOF only once every holder of the pipes (the grandchild) is dead"
        );
        let pid = std::fs::read_to_string(&pid_file)
            .expect("the grandchild started before the timeout")
            .trim()
            .to_string();
        assert!(!pid.is_empty());
        let mut alive = pid_alive(&pid);
        for _ in 0..100 {
            if !alive {
                break;
            }
            std::thread::sleep(Duration::from_millis(20));
            alive = pid_alive(&pid);
        }
        assert!(!alive, "grandchild {pid} survived the run_tests timeout");
    }
}

// Write isolation of the sparse overlay (Unix: symlinks, `sh`, inode numbers).
#[cfg(all(test, unix))]
mod isolation_tests {
    use super::{
        COPY_MAX_BYTES, LARGE_COPY_BUDGET_BYTES, Overlay, ScratchDir, TestRunSpec, spawn_and_wait,
        write_new_file,
    };
    use std::collections::BTreeSet;
    use std::fs;
    use std::os::unix::fs::MetadataExt as _;
    use std::path::Path;

    fn put(root: &Path, rel: &str, text: &str) -> std::io::Result<()> {
        let p = root.join(rel);
        if let Some(dir) = p.parent() {
            fs::create_dir_all(dir)?;
        }
        fs::write(p, text)
    }

    /// A file above [`COPY_MAX_BYTES`] (sparse: no bytes written).
    fn put_large(root: &Path, rel: &str) -> std::io::Result<u64> {
        let len = COPY_MAX_BYTES + 4096;
        fs::File::create(root.join(rel))?.set_len(len)?;
        Ok(len)
    }

    fn touched(dirs: &[&str]) -> BTreeSet<String> {
        dirs.iter().map(ToString::to_string).collect()
    }

    fn sh(ws: &Path, script: &str) -> Result<super::Outcome, String> {
        let spec = TestRunSpec::new("sh", vec!["-c".to_string(), script.to_string()], None, None);
        spawn_and_wait(&spec, ws, None)
    }

    #[test]
    fn overwriting_untouched_siblings_of_an_edited_file_never_mutates_repo_root() {
        let repo = ScratchDir::create().unwrap();
        let root = repo.path();
        put(root, "pkg/package.json", "{}\n").unwrap();
        put(root, "pkg/src/edited.ts", "export const a = 1;\n").unwrap();
        put(root, "pkg/src/sibling.ts", "export const b = 2;\n").unwrap();
        put(root, "pkg/src/notes.txt", "notes\n").unwrap();
        put(root, "pkg/src/fixture.json", "{\"k\":1}\n").unwrap();
        let big_len = put_large(root, "pkg/src/big.bin").unwrap();
        put(root, "docs/readme.md", "# docs\n").unwrap();
        let ws = ScratchDir::create().unwrap();
        let owned: BTreeSet<&str> = ["pkg/src/edited.ts"].into();
        let sources: BTreeSet<&str> = ["pkg/src/edited.ts", "pkg/src/sibling.ts"].into();
        let mut overlay = Overlay::default();
        overlay
            .walk(
                root,
                "",
                ws.path(),
                &touched(&["", "pkg", "pkg/src"]),
                &owned,
                &sources,
            )
            .unwrap();
        write_new_file(ws.path(), "pkg/src/edited.ts", "export const a = 2;\n").unwrap();
        // Every sibling is its own inode: nothing in a touched dir is linked to repo_root.
        assert_eq!(overlay.hardlinked_files, 0);
        assert_eq!((overlay.cloned_files, overlay.copied_files), (2, 3));
        assert_eq!(overlay.cloned_bytes, big_len + 20);
        for rel in ["pkg/src/sibling.ts", "pkg/src/notes.txt", "pkg/src/big.bin"] {
            let (a, b) = (root.join(rel), ws.path().join(rel));
            let (ma, mb) = (fs::metadata(&a).unwrap(), fs::symlink_metadata(&b).unwrap());
            assert!(mb.file_type().is_file(), "{rel} is not a regular file");
            assert_ne!(
                (ma.dev(), ma.ino()),
                (mb.dev(), mb.ino()),
                "{rel} shares its inode"
            );
        }
        // A misbehaving test: truncating overwrite, append, in-place rewrite, rename + delete.
        let out = sh(
            ws.path(),
            "set -e; cd pkg/src; printf HACKED > sibling.ts; printf X >> notes.txt; \
             printf Z | dd of=big.bin bs=1 seek=0 conv=notrunc 2>/dev/null; \
             printf Q | dd of=fixture.json bs=1 seek=1 conv=notrunc 2>/dev/null; \
             rm -f ../package.json; \
             cat edited.ts; echo WROTE",
        )
        .unwrap();
        assert!(out.success, "{}{}", out.stdout, out.stderr);
        assert!(out.stdout.contains("a = 2") && out.stdout.contains("WROTE"));
        assert_eq!(
            fs::read_to_string(root.join("pkg/src/sibling.ts")).unwrap(),
            "export const b = 2;\n"
        );
        assert_eq!(
            fs::read_to_string(root.join("pkg/src/notes.txt")).unwrap(),
            "notes\n"
        );
        assert_eq!(
            fs::read_to_string(root.join("pkg/src/fixture.json")).unwrap(),
            "{\"k\":1}\n"
        );
        assert_eq!(
            fs::read_to_string(root.join("pkg/src/edited.ts")).unwrap(),
            "export const a = 1;\n"
        );
        assert_eq!(
            fs::read_to_string(root.join("pkg/package.json")).unwrap(),
            "{}\n"
        );
        let big = fs::read(root.join("pkg/src/big.bin")).unwrap();
        assert_eq!(u64::try_from(big.len()).unwrap(), big_len);
        assert!(
            big.iter().all(|b| *b == 0),
            "big.bin was rewritten in place"
        );
    }

    #[test]
    fn tracked_build_inputs_are_isolated_in_full_delta_and_stable_overlays() {
        use super::{
            Materialization, ScaffoldCaps, Snapshot, WarmSlot, materialize, materialize_slot,
        };
        use std::collections::BTreeMap;
        use std::os::unix::fs::{PermissionsExt as _, symlink};

        let repo = ScratchDir::create().unwrap();
        let root = repo.path();
        let git = |args: &[&str]| {
            let output = sace_host::command("git")
                .args(args)
                .current_dir(root)
                .output()
                .unwrap();
            assert!(
                output.status.success(),
                "{args:?}: {}",
                String::from_utf8_lossy(&output.stderr)
            );
        };
        git(&["init", "-q"]);
        put(root, "pkg/Cargo.toml", "[package]\nname = \"fixture\"\n").unwrap();
        put(root, "pkg/src/lib.rs", "pub const A: i32 = 1;\n").unwrap();
        put(root, "pkg/ui/dist/app.js", "pinned asset\n").unwrap();
        put(
            root,
            "pkg/dist/default.js",
            "a tracked asset in an untouched build directory\n",
        )
        .unwrap();
        put(root, "pkg/ui/dist/staged.js", "checkout version\n").unwrap();
        put(root, "pkg/ui/dist/deleted.js", "obsolete asset\n").unwrap();
        let binary = root.join("pkg/ui/dist/image.bin");
        fs::write(&binary, b"\0\xff\x42").unwrap();
        fs::set_permissions(&binary, fs::Permissions::from_mode(0o755)).unwrap();
        symlink("app.js", root.join("pkg/ui/dist/linked.js")).unwrap();
        git(&["-c", "core.filemode=true", "add", "pkg"]);
        git(&[
            "-c",
            "user.name=Workspace Test",
            "-c",
            "user.email=workspace@example.invalid",
            "-c",
            "commit.gpgsign=false",
            "commit",
            "-qm",
            "Tracked fixture",
        ]);
        put(root, "pkg/ui/dist/app.js", "working-tree artifact\n").unwrap();
        put(root, "pkg/ui/dist/index-only.js", "user staged artifact\n").unwrap();
        git(&["add", "pkg/ui/dist/app.js", "pkg/ui/dist/index-only.js"]);
        put(root, "pkg/ui/dist/untracked.js", "generated output\n").unwrap();

        let files = BTreeMap::from([
            (
                "pkg/src/lib.rs".to_string(),
                "pub const A: i32 = 2;\n".to_string(),
            ),
            (
                "pkg/ui/dist/staged.js".to_string(),
                "staged version\n".to_string(),
            ),
        ]);
        let deleted = BTreeSet::from(["pkg/ui/dist/deleted.js"]);
        let sources = BTreeSet::from(["pkg/src/lib.rs".to_string()]);
        let assert_workspace = |ws: &Path| {
            assert_eq!(
                fs::read(ws.join("pkg/dist/default.js")).unwrap(),
                b"a tracked asset in an untouched build directory\n"
            );
            assert_eq!(
                fs::read(ws.join("pkg/ui/dist/app.js")).unwrap(),
                b"pinned asset\n"
            );
            assert_eq!(
                fs::read(ws.join("pkg/ui/dist/staged.js")).unwrap(),
                b"staged version\n"
            );
            assert_eq!(
                fs::read(ws.join("pkg/ui/dist/image.bin")).unwrap(),
                b"\0\xff\x42"
            );
            assert_ne!(
                fs::metadata(ws.join("pkg/ui/dist/image.bin"))
                    .unwrap()
                    .permissions()
                    .mode()
                    & 0o111,
                0
            );
            for absent in ["deleted.js", "untracked.js", "linked.js", "index-only.js"] {
                assert!(
                    fs::symlink_metadata(ws.join("pkg/ui/dist").join(absent)).is_err(),
                    "{absent} leaked into projection"
                );
            }
            assert!(
                fs::symlink_metadata(ws.join("pkg/ui/dist"))
                    .unwrap()
                    .is_dir()
            );
        };
        for delta in [false, true] {
            let plan = Materialization {
                snapshot: Snapshot::default(),
                project: None,
                deleted_paths: BTreeSet::new(),
                source_paths: sources.clone(),
                delta,
                note: None,
            };
            let scratch = ScratchDir::create().unwrap();
            materialize(
                Some(root),
                &plan,
                &files,
                &deleted,
                scratch.path(),
                &BTreeSet::new(),
                Overlay::default(),
            )
            .unwrap();
            assert_workspace(scratch.path());

            let slot = ScratchDir::create().unwrap();
            let warm = WarmSlot::default();
            let run = |warm: Option<&WarmSlot>| {
                materialize_slot(
                    slot.path(),
                    Some(root),
                    &plan,
                    &files,
                    &deleted,
                    ScaffoldCaps::default(),
                    warm,
                )
                .unwrap()
            };
            let cold = run(Some(&warm));
            assert_eq!(cold.sync.state, "cold");
            assert_workspace(&cold.workspace);
            let repeated = run(Some(&warm));
            assert_eq!(repeated.sync.state, "warm");
            assert_workspace(&repeated.workspace);

            let dist = slot.path().join("pkg/ui/dist");
            fs::write(dist.join("app.js"), "modified in test\n").unwrap();
            put(slot.path(), "pkg/ui/dist/untracked.js", "from old run\n").unwrap();
            assert_workspace(&run(Some(&warm)).workspace);

            // A test can replace a build directory with a link. Repair the directory
            // before writing any asset, then sweep stale entries inside it.
            fs::remove_dir_all(&dist).unwrap();
            symlink(root.join("pkg/ui/dist"), &dist).unwrap();
            assert_workspace(&run(Some(&warm)).workspace);

            // A cold resync must also restore executable mode when bytes are unchanged.
            let binary = dist.join("image.bin");
            fs::set_permissions(&binary, fs::Permissions::from_mode(0o644)).unwrap();
            assert_workspace(&run(None).workspace);
        }
        assert_eq!(
            fs::read(root.join("pkg/ui/dist/app.js")).unwrap(),
            b"working-tree artifact\n"
        );
    }

    #[test]
    fn only_over_budget_large_files_are_hard_linked() {
        let repo = ScratchDir::create().unwrap();
        let root = repo.path();
        put(root, "src/lib.ts", "x\n").unwrap();
        put_large(root, "src/huge.bin").unwrap();
        let ws = ScratchDir::create().unwrap();
        let mut overlay = Overlay {
            large_copied_bytes: LARGE_COPY_BUDGET_BYTES,
            ..Overlay::default()
        };
        overlay
            .walk(
                root,
                "",
                ws.path(),
                &touched(&["", "src"]),
                &BTreeSet::new(),
                &["src/lib.ts"].into(),
            )
            .unwrap();
        // The budget is spent: the large file is the (reported) residual hard link.
        assert_eq!(
            (
                overlay.hardlinked_files,
                overlay.cloned_files,
                overlay.copied_files
            ),
            (1, 1, 0)
        );
    }

    #[test]
    fn sparse_overlay_materialization_stays_proportional_to_touched_dirs() {
        let repo = ScratchDir::create().unwrap();
        let root = repo.path();
        put(root, "package.json", "{}\n").unwrap();
        for i in 0..300 {
            put(root, &format!("pkg/src/m{i}.ts"), "export const x = 1;\n").unwrap();
        }
        put(root, "pkg/package.json", "{}\n").unwrap();
        for i in 0..3_000 {
            put(root, &format!("docs/p{}/page{i}.md", i % 30), "# doc\n").unwrap();
        }
        for i in 0..1_000 {
            put(root, &format!("node_modules/d{}/f{i}.js", i % 20), "x\n").unwrap();
        }
        for i in 0..50 {
            put(root, &format!("other/src/o{i}.ts"), "y\n").unwrap();
        }
        let sources: BTreeSet<String> = (0..300).map(|i| format!("pkg/src/m{i}.ts")).collect();
        let sources: BTreeSet<&str> = sources.iter().map(String::as_str).collect();
        let owned: BTreeSet<&str> = ["pkg/src/m0.ts"].into();
        let ws = ScratchDir::create().unwrap();
        let mut overlay = Overlay::default();
        let started = super::wall_clock_now();
        overlay
            .walk(
                root,
                "",
                ws.path(),
                &touched(&["", "pkg", "pkg/src"]),
                &owned,
                &sources,
            )
            .unwrap();
        let ms = super::elapsed_ms(started);
        println!("[sparse-overlay] 300-file touched package + 4,050 untouched files: {ms} ms");
        // Work is O(files of touched dirs): docs / node_modules / other are ONE symlink each.
        assert_eq!(overlay.linked_dirs, 3);
        assert_eq!(overlay.cloned_files, 299);
        assert_eq!(overlay.copied_files, 2);
        assert_eq!(overlay.hardlinked_files, 0);
        for d in ["docs", "node_modules", "other"] {
            assert!(
                fs::symlink_metadata(ws.path().join(d))
                    .unwrap()
                    .file_type()
                    .is_symlink()
            );
        }
        assert!(ms < 2_000, "sparse overlay took {ms} ms");
    }
}

// `impacted_only` command construction for Vitest / Nx / Xcode / Gradle.
#[cfg(test)]
mod affected_runner_tests {
    use super::{ImpactRun, ScratchDir, TestRunSpec, apply_impact_plan_in};
    use crate::runner_impact::{ImpactTestPlan, ImpactedTest};
    use std::fs;
    use std::path::Path;

    /// An impact plan selecting `(path, runner, kind, name)` tests.
    fn plan(tests: &[(&str, &str, &str, &str)]) -> ImpactTestPlan {
        let mut plan = ImpactTestPlan {
            visited_symbols: 7,
            ..ImpactTestPlan::default()
        };
        for (path, runner, kind, name) in tests {
            plan.tests.push(ImpactedTest {
                symbol_id: format!("s:{path}:{name}"),
                name: (*name).to_string(),
                kind: (*kind).to_string(),
                language: "x".to_string(),
                container_id: format!("c:{path}"),
                path: (*path).to_string(),
                runner: (*runner).to_string(),
                filters: vec![(*name).to_string()],
                depth: 1,
            });
        }
        plan
    }

    fn spec(command: &str, args: &[&str]) -> TestRunSpec {
        TestRunSpec::new(
            command,
            args.iter().map(ToString::to_string).collect(),
            None,
            None,
        )
    }

    fn run(
        command: &str,
        args: &[&str],
        plan: &ImpactTestPlan,
        root: Option<&Path>,
    ) -> (Vec<String>, ImpactRun) {
        let (s, r) = apply_impact_plan_in(spec(command, args), plan, root);
        (s.args, r)
    }

    fn put(root: &Path, rel: &str, text: &str) -> std::io::Result<()> {
        let p = root.join(rel);
        if let Some(dir) = p.parent() {
            fs::create_dir_all(dir)?;
        }
        fs::write(p, text)
    }

    /// The run kept the FULL command; its note contains `why`.
    fn assert_full(out: &(Vec<String>, ImpactRun), args: &[&str], why: &str) {
        assert_eq!(out.0, args, "{:?}", out.1);
        assert!(out.1.tests.is_none(), "{:?}", out.1);
        let note = out.1.note.clone().unwrap_or_default();
        assert!(
            note.contains("ran the FULL command") && note.contains(why),
            "{note}"
        );
    }

    fn js_plan() -> ImpactTestPlan {
        plan(&[
            ("src/a.test.ts", "node", "test", "adds"),
            ("src/ui/b.spec.tsx", "node", "test", "renders"),
        ])
    }

    #[test]
    fn vitest_direct_and_launcher_forms_append_impacted_test_files() {
        let p = js_plan();
        let (args, r) = run("vitest", &["run"], &p, None);
        assert_eq!(args, ["run", "src/a.test.ts", "src/ui/b.spec.tsx"]);
        assert_eq!(
            r.tests.as_deref(),
            Some(&["src/a.test.ts".to_string(), "src/ui/b.spec.tsx".to_string()][..])
        );
        assert!(r.note.unwrap().contains("2 impacted `vitest` test file(s)"));
        let (args, _) = run("npx", &["vitest", "run", "--reporter", "dot"], &p, None);
        assert_eq!(
            args,
            [
                "vitest",
                "run",
                "--reporter",
                "dot",
                "src/a.test.ts",
                "src/ui/b.spec.tsx"
            ]
        );
        let (args, _) = run("pnpm", &["exec", "vitest", "run"], &p, None);
        assert_eq!(args[..3], ["exec", "vitest", "run"]);
        let (args, _) = run("./node_modules/.bin/vitest", &[], &p, None);
        assert_eq!(args, ["src/a.test.ts", "src/ui/b.spec.tsx"]);
    }

    #[test]
    fn vitest_monorepo_package_runs_only_its_own_impacted_files() {
        let p = plan(&[
            ("packages/web/src/x.test.ts", "node", "test", "x"),
            ("packages/api/src/y.test.ts", "node", "test", "y"),
        ]);
        let (args, r) = run("pnpm", &["-C", "packages/web", "vitest", "run"], &p, None);
        assert_eq!(
            args,
            ["-C", "packages/web", "vitest", "run", "src/x.test.ts"]
        );
        assert_eq!(r.tests.as_deref(), Some(&["src/x.test.ts".to_string()][..]));
        let out = run("pnpm", &["--dir=packages/docs", "vitest", "run"], &p, None);
        assert_full(
            &out,
            &["--dir=packages/docs", "vitest", "run"],
            "no impacted `vitest`",
        );
        // Workspace filters would need a package scan: run in full.
        let out = run("pnpm", &["--filter", "web", "test"], &p, None);
        assert_full(&out, &["--filter", "web", "test"], "workspace filters");
    }

    #[test]
    fn vitest_package_json_scripts_and_custom_wrappers_are_narrowed() {
        let repo = ScratchDir::create().unwrap();
        let root = repo.path();
        put(
            root,
            "package.json",
            r#"{ "scripts": { "test": "tsc -b && vitest run --coverage",
                 "dad-test": "cross-env TZ=UTC vitest", "lint": "eslint .",
                 "e2e": "vitest run && echo done" } }"#,
        )
        .unwrap();
        put(
            root,
            "packages/web/package.json",
            r#"{ "name": "web", "scripts": { "test": "vitest run" } }"#,
        )
        .unwrap();
        let p = plan(&[
            ("src/a.test.ts", "node", "test", "a"),
            ("packages/web/src/w.test.tsx", "node", "test", "w"),
        ]);
        let r = Some(root);
        let (args, _) = run("npm", &["test"], &p, r);
        assert_eq!(
            args,
            ["test", "--", "packages/web/src/w.test.tsx", "src/a.test.ts"]
        );
        let (args, _) = run("npm", &["run", "test", "--", "--reporter=dot"], &p, r);
        assert_eq!(
            args,
            [
                "run",
                "test",
                "--",
                "--reporter=dot",
                "packages/web/src/w.test.tsx",
                "src/a.test.ts"
            ]
        );
        let (args, _) = run("pnpm", &["dad-test"], &p, r);
        assert_eq!(
            args,
            ["dad-test", "packages/web/src/w.test.tsx", "src/a.test.ts"]
        );
        let (args, _) = run("yarn", &["--cwd", "packages/web", "test"], &p, r);
        assert_eq!(args, ["--cwd", "packages/web", "test", "src/w.test.tsx"]);
        // Not a Vitest script / appended args would reach `echo`: the full command.
        let out = run("npm", &["run", "lint"], &p, r);
        assert_full(&out, &["run", "lint"], "not a recognized test runner");
        let out = run("npm", &["run", "e2e"], &p, r);
        assert_full(&out, &["run", "e2e"], "not a recognized test runner");
    }

    #[test]
    fn vitest_never_appends_unsafe_paths_or_overrides_an_explicit_selection() {
        for bad in [
            "src/$(touch pwned).test.ts",
            "src/a b.test.ts",
            "src/`id`.test.ts",
            "src/a;rm -rf.test.ts",
            "-c=evil.test.ts",
        ] {
            let p = plan(&[
                (bad, "node", "test", "t"),
                ("src/ok.test.ts", "node", "test", "o"),
            ]);
            let out = run("npm", &["test"], &p, None);
            // Without repo_root `npm test` cannot read scripts: never narrowed.
            assert_eq!(out.0, ["test"]);
            let out = run("vitest", &["run"], &p, None);
            assert_full(&out, &["run"], "unsafe characters");
        }
        let p = js_plan();
        let out = run("vitest", &["run", "src/only.test.ts"], &p, None);
        assert_full(&out, &["run", "src/only.test.ts"], "already selects");
        let out = run("vitest", &["related", "src/a.ts"], &p, None);
        assert_full(&out, &["related", "src/a.ts"], "not narrowed");
        let out = run("vitest", &["run", "--root", "web"], &p, None);
        assert_full(&out, &["run", "--root", "web"], "moves the Vitest root");
        // A node:test file outside Vitest's default include is never passed as a filter.
        let p = plan(&[("src/__tests__/a.ts", "node", "test", "a")]);
        let out = run("vitest", &["run"], &p, None);
        assert_full(&out, &["run"], "not a Vitest test file");
        // A global configuration edit still requires the original command.
        let mut fb = js_plan();
        fb.fallback_to_full = true;
        fb.fallback_reason = Some("touched `vite.config.ts`".into());
        let out = run("vitest", &["run"], &fb, None);
        assert_full(&out, &["run"], "vite.config.ts");
    }

    #[test]
    fn node_derives_filters_from_tests_without_serialized_suggestions() {
        let p = plan(&[("src/a.test.js", "node", "test", "a")]);
        let (args, result) = run("node", &["--test"], &p, None);
        assert_eq!(args, ["--test", "--test-name-pattern", "a"]);
        assert!(result.tests.is_some());

        let p = plan(&[("src/lib.rs", "cargo", "function", "test_a")]);
        let out = run("node", &["--test"], &p, None);
        assert_full(&out, &["--test"], "no impacted `node` tests");
    }

    #[test]
    fn vitest_script_bodies_are_checked_like_the_callers_arguments() {
        let repo = ScratchDir::create().unwrap();
        let root = repo.path();
        put(
            root,
            "package.json",
            r#"{ "scripts": { "rooted": "vitest run --root web", "unit": "vitest run src/unit",
                 "pass": "NODE_ENV=test vitest run --passWithNoTests",
                 "ok": "NODE_ENV=test vitest run --reporter=dot" } }"#,
        )
        .unwrap();
        let p = js_plan();
        let r = Some(root);
        let out = run("npm", &["run", "rooted"], &p, r);
        assert_full(&out, &["run", "rooted"], "moves the Vitest root");
        let out = run("npm", &["run", "unit"], &p, r);
        assert_full(&out, &["run", "unit"], "already selects `src/unit`");
        let out = run("npm", &["run", "pass"], &p, r);
        assert_full(&out, &["run", "pass"], "--passWithNoTests");
        let out = run("vitest", &["run", "--passWithNoTests"], &p, None);
        assert_full(&out, &["run", "--passWithNoTests"], "--passWithNoTests");
        let (args, _) = run("npm", &["run", "ok"], &p, r);
        assert_eq!(
            args,
            ["run", "ok", "--", "src/a.test.ts", "src/ui/b.spec.tsx"]
        );
    }

    fn nx_repo() -> ScratchDir {
        let repo = ScratchDir::create().unwrap();
        let root = repo.path();
        put(root, "nx.json", "{}").unwrap();
        put(root, "package.json", r#"{ "name": "acme" }"#).unwrap();
        put(root, "libs/ui/project.json", r#"{ "name": "ui" }"#).unwrap();
        put(root, "apps/web/package.json", r#"{ "name": "@acme/web" }"#).unwrap();
        put(root, "libs/bad/project.json", r#"{ "name": "bad;rm" }"#).unwrap();
        repo
    }

    #[test]
    fn nx_affected_run_many_and_single_project_forms() {
        let repo = nx_repo();
        let r = Some(repo.path());
        let p = plan(&[
            ("libs/ui/src/b.test.ts", "node", "test", "b"),
            ("apps/web/src/a.spec.ts", "node", "test", "a"),
        ]);
        let (args, run_) = run(
            "npx",
            &[
                "nx",
                "affected",
                "-t",
                "test",
                "--base=main",
                "--head",
                "HEAD",
                "--parallel=3",
            ],
            &p,
            r,
        );
        assert_eq!(
            args,
            [
                "nx",
                "run-many",
                "-t",
                "test",
                "--parallel=3",
                "--projects=@acme/web,ui"
            ]
        );
        assert!(run_.note.unwrap().contains("rewritten to `nx run-many`"));
        let (args, _) = run("nx", &["affected:test"], &p, r);
        assert_eq!(args, ["run-many", "-t", "test", "--projects=@acme/web,ui"]);
        let (args, _) = run(
            "nx",
            &["run-many", "-t", "test", "--projects=ui,other"],
            &p,
            r,
        );
        assert_eq!(args, ["run-many", "-t", "test", "--projects=ui"]);
        let (args, _) = run("nx", &["run", "ui:test"], &p, r);
        assert_eq!(args, ["run", "ui:test", "--", "src/b.test.ts"]);
        let (args, run_) = run("pnpm", &["nx", "test", "@acme/web"], &p, r);
        assert_eq!(args, ["nx", "test", "@acme/web", "--", "src/a.spec.ts"]);
        assert_eq!(
            run_.tests.as_deref(),
            Some(&["src/a.spec.ts".to_string()][..])
        );
        let out = run("nx", &["run", "docs:test"], &p, r);
        assert_full(&out, &["run", "docs:test"], "no impacted `nx`");
    }

    #[test]
    fn nx_only_narrows_the_test_target() {
        let repo = nx_repo();
        let r = Some(repo.path());
        let p = plan(&[("libs/ui/src/b.test.ts", "node", "test", "b")]);
        for args in [
            &["build", "ui"][..],
            &["run", "ui:lint"],
            &["ui:build"],
            &["affected", "-t", "lint,test"],
            &["affected:build"],
            &["run-many", "--target=build", "--all"],
            &["run-many", "--all"],
        ] {
            let out = run("nx", args, &p, r);
            assert_full(&out, args, "`test`");
        }
        let (args, _) = run("nx", &["run", "ui:test:ci"], &p, r);
        assert_eq!(args, ["run", "ui:test:ci", "--", "src/b.test.ts"]);
        let (args, _) = run("nx", &["run-many", "--targets=test", "--all"], &p, r);
        assert_eq!(args, ["run-many", "--targets=test", "--projects=ui"]);
    }

    #[test]
    fn nx_refuses_unsafe_projects_and_missing_workspaces() {
        let repo = nx_repo();
        let p = plan(&[("libs/bad/src/x.test.ts", "node", "test", "x")]);
        let out = run("nx", &["affected", "-t", "test"], &p, Some(repo.path()));
        assert_full(&out, &["affected", "-t", "test"], "unsafe characters");
        let p = plan(&[("tools/x.test.ts", "node", "test", "x")]);
        let out = run("nx", &["affected", "-t", "test"], &p, Some(repo.path()));
        assert_full(&out, &["affected", "-t", "test"], "no Nx project owns");
        let empty = ScratchDir::create().unwrap();
        let out = run("nx", &["affected", "-t", "test"], &p, Some(empty.path()));
        assert_full(&out, &["affected", "-t", "test"], "no `nx.json`");
        let out = run("nx", &["affected", "-t", "test"], &p, None);
        assert_full(&out, &["affected", "-t", "test"], "no repo_root");
    }

    #[test]
    fn xcodebuild_gets_only_testing_per_impacted_class_or_method() {
        let p = plan(&[
            (
                "App/AppTests/LoginTests.swift",
                "xcode",
                "class",
                "LoginTests",
            ),
            (
                "Tests/CoreTests/ParserTests.swift",
                "xcode",
                "method",
                "ParserTests.testParse",
            ),
            ("src/a.test.ts", "node", "test", "ignored"),
        ]);
        let base = [
            "-scheme",
            "App",
            "-destination",
            "platform=iOS Simulator,name=iPhone 16",
            "test",
        ];
        let (args, r) = run("xcodebuild", &base, &p, None);
        let mut want: Vec<String> = base.iter().map(ToString::to_string).collect();
        want.push("-only-testing:AppTests/LoginTests".into());
        want.push("-only-testing:CoreTests/ParserTests/testParse".into());
        assert_eq!(args, want);
        assert_eq!(r.tests.as_ref().map(Vec::len), Some(2));
        // An unqualified method's class is never guessed from its file name.
        let p = plan(&[("AppTests/FooTests.swift", "xcode", "method", "testFoo")]);
        let out = run("xcodebuild", &["test"], &p, None);
        assert_full(&out, &["test"], "cannot derive the XCTest class");
        let p = plan(&[("AppTests/X.swift", "xcode", "class", "Login;Tests")]);
        let out = run("xcodebuild", &["test"], &p, None);
        assert_full(&out, &["test"], "cannot derive");
        let p = plan(&[("Sources/X.swift", "xcode", "class", "XTests")]);
        let out = run("xcodebuild", &["test"], &p, None);
        assert_full(&out, &["test"], "no `*Tests` target directory");
        let out = run("xcodebuild", &["build"], &p, None);
        assert_full(&out, &["build"], "no `test`");
        let out = run("xcodebuild", &["test", "-only-testing:A/B"], &p, None);
        assert_full(&out, &["test", "-only-testing:A/B"], "already selects");
    }

    fn gradle_repo() -> ScratchDir {
        let repo = ScratchDir::create().unwrap();
        let root = repo.path();
        put(root, "settings.gradle", "include 'app', 'libs:core'").unwrap();
        put(root, "build.gradle", "").unwrap();
        put(root, "app/build.gradle.kts", "").unwrap();
        put(root, "libs/core/build.gradle", "").unwrap();
        repo
    }

    #[test]
    fn gradle_test_task_is_split_per_project_with_tests_filters() {
        let repo = gradle_repo();
        let r = Some(repo.path());
        let p = plan(&[
            (
                "app/src/test/kotlin/com/acme/LoginTest.kt",
                "gradle",
                "class",
                "LoginTest",
            ),
            (
                "libs/core/src/test/java/com/acme/core/ParserTest.java",
                "gradle",
                "method",
                "testParse",
            ),
            ("src/test/java/RootTest.java", "gradle", "class", "RootTest"),
            ("src/a.test.ts", "node", "test", "ignored"),
        ]);
        let (args, run_) = run("./gradlew", &["--offline", "test", "--info"], &p, r);
        assert_eq!(
            args,
            [
                "--offline",
                ":test",
                "--tests",
                "RootTest",
                ":app:test",
                "--tests",
                "com.acme.LoginTest",
                ":libs:core:test",
                "--tests",
                "com.acme.core.ParserTest",
                "--info"
            ]
        );
        assert!(
            run_.note
                .unwrap()
                .contains("3 impacted `gradle` test class(es)")
        );
        let (args, _) = run("gradle", &[":app:test"], &p, r);
        assert_eq!(args, [":app:test", "--tests", "com.acme.LoginTest"]);
        let out = run("gradle", &[":docs:test"], &p, r);
        assert_full(&out, &[":docs:test"], "no impacted `gradle`");
    }

    #[test]
    fn gradle_refuses_ambiguous_or_unsafe_selections() {
        let repo = gradle_repo();
        let r = Some(repo.path());
        let p = plan(&[(
            "app/src/test/kotlin/com/acme/LoginTest.kt",
            "gradle",
            "method",
            "logs_in",
        )]);
        let out = run("gradle", &["test"], &p, r);
        assert_full(&out, &["test"], "cannot derive the test class");
        let p = plan(&[(
            "app/src/test/java/com/ac$me/XTest.java",
            "gradle",
            "class",
            "XTest",
        )]);
        let out = run("gradle", &["test"], &p, r);
        assert_full(&out, &["test"], "non-identifier package");
        let p = plan(&[(
            "tools/src/test/java/a/XTest.java",
            "gradle",
            "class",
            "XTest",
        )]);
        let out = run("gradle", &["test"], &p, r);
        assert_full(&out, &["test"], "no build.gradle");
        let p = plan(&[("app/src/test/java/a/XTest.java", "gradle", "class", "XTest")]);
        let out = run("gradle", &["test", "--tests", "a.Other"], &p, r);
        assert_full(&out, &["test", "--tests", "a.Other"], "already selects");
        let out = run("gradle", &[":app:test", ":libs:core:test"], &p, r);
        assert_full(
            &out,
            &[":app:test", ":libs:core:test"],
            "exactly one `test` task",
        );
        let out = run("gradle", &["build"], &p, r);
        assert_full(&out, &["build"], "exactly one `test` task");
    }
}

#[cfg(test)]
mod cargo_target_dir_tests {
    use super::{TestRunSpec, cargo_target_dir, isolated_cargo_target_dir};
    use std::path::Path;

    #[test]
    fn the_spec_env_target_dir_wins_over_the_isolated_default() {
        let root = Path::new("/repo");
        let plain = TestRunSpec::new("cargo", vec!["test".to_string()], None, None);
        assert_eq!(
            cargo_target_dir(&plain, Some(root)),
            isolated_cargo_target_dir(Some(root))
        );
        let slotted = plain
            .clone()
            .with_default_cargo_target_dir(Path::new("/t/slot-1"));
        assert_eq!(
            cargo_target_dir(&slotted, Some(root)),
            Path::new("/t/slot-1")
        );
        // An explicit caller dir is kept: the slot default never overrides it.
        let mut explicit = plain;
        explicit
            .env
            .push(("CARGO_TARGET_DIR".to_string(), "/mine".to_string()));
        let explicit = explicit.with_default_cargo_target_dir(Path::new("/t/slot-0"));
        assert_eq!(cargo_target_dir(&explicit, Some(root)), Path::new("/mine"));
        assert_eq!(
            explicit
                .env
                .iter()
                .filter(|(k, _)| k == "CARGO_TARGET_DIR")
                .count(),
            1
        );
    }
}

#[cfg(test)]
mod build_budget_tests {
    use super::{build_niceness, cargo_build_jobs};
    #[cfg(unix)]
    use super::{child_command, program_resolves};

    #[test]
    fn cargo_build_jobs_keeps_explicit_values_and_defaults_from_the_cores() {
        assert_eq!(cargo_build_jobs(Some("3"), Some("9"), Some("12"), 15), "3");
        assert_eq!(cargo_build_jobs(None, Some("9"), Some("12"), 15), "9");
        assert_eq!(cargo_build_jobs(Some(" "), Some("9"), None, 15), "9");
        assert_eq!(cargo_build_jobs(None, None, Some("12"), 15), "12");
        for junk in [None, Some(""), Some("0"), Some("-1"), Some("lots")] {
            assert_eq!(cargo_build_jobs(None, None, junk, 15), "5", "{junk:?}");
        }
        assert_eq!(cargo_build_jobs(None, None, None, 1), "2");
        assert_eq!(cargo_build_jobs(None, None, None, 8), "2");
        assert_eq!(cargo_build_jobs(None, None, None, 64), "6");
    }

    #[test]
    fn build_niceness_defaults_to_ten_and_zero_disables() {
        assert_eq!(build_niceness(None), Some(10));
        assert_eq!(build_niceness(Some("nope")), Some(10));
        assert_eq!(build_niceness(Some("4")), Some(4));
        assert_eq!(build_niceness(Some("99")), Some(19));
        assert_eq!(build_niceness(Some("0")), None);
        assert_eq!(build_niceness(Some("-3")), None);
    }

    // `nice` and `sh` are Unix tools; Windows resolution is covered by `windows_overlay_tests`.
    #[cfg(unix)]
    #[test]
    fn only_a_resolvable_command_is_wrapped_in_nice() {
        let cwd = std::env::temp_dir();
        let path = std::env::var_os("PATH");
        let nice = sace_host::resolve_program(super::NICE_BIN, None);
        let nice = nice.as_deref();
        assert!(program_resolves("sh", &cwd, path.as_deref()));
        assert!(!program_resolves(
            "definitely-not-a-binary-sace",
            &cwd,
            path.as_deref()
        ));
        assert!(!program_resolves("", &cwd, path.as_deref()));
        let missing = child_command(
            "definitely-not-a-binary-sace",
            Some(10),
            nice,
            &cwd,
            path.as_deref(),
        );
        assert_eq!(missing.get_program(), "definitely-not-a-binary-sace");
        let off = child_command("sh", None, nice, &cwd, path.as_deref());
        assert_eq!(off.get_program(), "sh");
        let no_nice = child_command("sh", Some(10), None, &cwd, path.as_deref());
        assert_eq!(no_nice.get_program(), "sh");
        if let Some(nice) = nice {
            let on = child_command("sh", Some(10), Some(nice), &cwd, path.as_deref());
            assert_eq!(on.get_program(), std::path::absolute(nice).unwrap());
            assert_eq!(on.get_args().collect::<Vec<_>>(), ["-n", "10", "sh"]);
        }
    }
}

// Windows sandbox: links of untouched directories, `.cmd` shims and plain working dirs.
#[cfg(all(test, windows))]
mod windows_overlay_tests {
    use super::{
        Overlay, ScratchDir, TestRunSpec, junction, link_any, pathext_program, plain_path,
        spawn_and_wait, strip_verbatim_drive,
    };
    use std::collections::BTreeSet;
    use std::fs;
    use std::path::{Path, PathBuf};

    fn put(root: &Path, rel: &str, text: &str) -> std::io::Result<()> {
        let p = root.join(rel);
        if let Some(parent) = p.parent() {
            fs::create_dir_all(parent)?;
        }
        fs::write(p, text)
    }

    #[test]
    fn verbatim_drive_paths_become_plain_and_others_are_kept() {
        assert_eq!(strip_verbatim_drive(r"\\?\C:\Users\x"), Some(r"C:\Users\x"));
        assert_eq!(strip_verbatim_drive(r"\\?\UNC\srv\share"), None);
        assert_eq!(strip_verbatim_drive(r"C:\Users\x"), None);
        assert_eq!(
            plain_path(PathBuf::from(r"\\?\D:\repo")),
            PathBuf::from(r"D:\repo")
        );
        let ws = ScratchDir::create().unwrap();
        assert!(
            !ws.path().to_string_lossy().starts_with(r"\\?\"),
            "the sandbox dir is a plain path: {}",
            ws.path().display()
        );
    }

    #[test]
    fn untouched_dirs_are_reachable_and_removing_the_sandbox_keeps_repo_root() {
        let repo = ScratchDir::create().unwrap();
        put(
            repo.path(),
            "node_modules/m/index.js",
            "module.exports = 1;\n",
        )
        .unwrap();
        put(repo.path(), "backend/app.py", "x = 1\n").unwrap();
        put(repo.path(), "README.md", "hi\n").unwrap();
        let ws = ScratchDir::create().unwrap();
        let mut overlay = Overlay::default();
        overlay
            .walk(
                repo.path(),
                "",
                ws.path(),
                &BTreeSet::new(),
                &BTreeSet::new(),
                &BTreeSet::new(),
            )
            .unwrap();
        assert_eq!(overlay.linked_dirs, 2, "backend/ and node_modules/");
        assert_eq!(
            fs::read_to_string(ws.path().join("node_modules/m/index.js")).unwrap(),
            "module.exports = 1;\n"
        );
        assert_eq!(
            fs::read_to_string(ws.path().join("backend/app.py")).unwrap(),
            "x = 1\n"
        );
        drop(ws);
        assert!(repo.path().join("node_modules/m/index.js").is_file());
        assert!(repo.path().join("backend/app.py").is_file());
    }

    #[test]
    fn a_junction_needs_no_privilege_and_its_removal_keeps_the_target() {
        let repo = ScratchDir::create().unwrap();
        put(repo.path(), "pkg/inner.txt", "kept\n").unwrap();
        let ws = ScratchDir::create().unwrap();
        junction(&repo.path().join("pkg"), &ws.path().join("pkg")).unwrap();
        assert!(
            fs::symlink_metadata(ws.path().join("pkg"))
                .unwrap()
                .file_type()
                .is_symlink()
        );
        assert_eq!(
            fs::read_to_string(ws.path().join("pkg/inner.txt")).unwrap(),
            "kept\n"
        );
        drop(ws);
        assert_eq!(
            fs::read_to_string(repo.path().join("pkg/inner.txt")).unwrap(),
            "kept\n"
        );
    }

    #[test]
    fn linked_files_and_dangling_targets_never_fail_the_overlay() {
        let repo = ScratchDir::create().unwrap();
        put(repo.path(), "data.txt", "bytes\n").unwrap();
        let ws = ScratchDir::create().unwrap();
        link_any(&repo.path().join("data.txt"), &ws.path().join("data.txt")).unwrap();
        assert_eq!(
            fs::read_to_string(ws.path().join("data.txt")).unwrap(),
            "bytes\n"
        );
        link_any(&repo.path().join("missing"), &ws.path().join("missing")).unwrap();
        assert!(fs::symlink_metadata(ws.path().join("missing")).is_err());
    }

    #[test]
    fn cmd_shims_resolve_through_pathext() {
        let bin = ScratchDir::create().unwrap();
        put(bin.path(), "tool.cmd", "@echo off\r\n").unwrap();
        put(bin.path(), "tool", "#!/bin/sh\n").unwrap();
        put(bin.path(), "both.exe", "").unwrap();
        put(bin.path(), "both.cmd", "").unwrap();
        let path = std::env::join_paths([bin.path()]).unwrap();
        let find = |p: &str| pathext_program(p, bin.path(), Some(&path), None);
        assert_eq!(
            find("tool"),
            Some(bin.path().join("tool.cmd")),
            "never the extensionless sh script"
        );
        assert_eq!(find("TOOL.CMD"), Some(bin.path().join("TOOL.CMD")));
        assert_eq!(
            find("both"),
            Some(bin.path().join("both.exe")),
            "PATHEXT order"
        );
        assert_eq!(
            pathext_program("both", bin.path(), Some(&path), Some(".CMD;.EXE")),
            Some(bin.path().join("both.cmd"))
        );
        assert_eq!(find(r".\tool"), Some(bin.path().join(r".\tool.cmd")));
        assert_eq!(find("absent"), None);
        assert_eq!(find(""), None);
    }

    #[test]
    fn a_cmd_shim_runs_by_bare_name_in_the_plain_sandbox_dir() {
        let bin = ScratchDir::create().unwrap();
        put(
            bin.path(),
            "shim.cmd",
            "@echo off\r\necho arg=%~1\r\necho cwd=%CD%\r\n",
        )
        .unwrap();
        let ws = ScratchDir::create().unwrap();
        let mut path = vec![bin.path().to_path_buf()];
        path.extend(std::env::split_paths(
            &std::env::var_os("PATH").unwrap_or_default(),
        ));
        let mut spec = TestRunSpec::new("shim", vec!["a b".to_string()], Some(30_000), None);
        spec.env = vec![(
            "PATH".to_string(),
            std::env::join_paths(path)
                .unwrap()
                .to_string_lossy()
                .to_string(),
        )];
        let out = spawn_and_wait(&spec, ws.path(), None).unwrap();
        assert!(out.success, "{}", out.stderr);
        assert!(out.stdout.contains("arg=a b"), "{}", out.stdout);
        assert!(
            out.stdout.contains(&format!("cwd={}", ws.path().display())),
            "cmd.exe ran in the sandbox, not C:\\Windows: {}",
            out.stdout
        );
    }
}

// Unix only: `sh`, `ps` and process groups.
#[cfg(all(test, unix))]
mod build_budget_spawn_tests {
    use super::{ScratchDir, TestRunSpec, build_niceness, cargo_build_jobs, spawn_and_wait};

    fn sh(script: &str, env: &[(&str, &str)]) -> Result<super::Outcome, String> {
        let dir = ScratchDir::create()?;
        let mut spec = TestRunSpec::new(
            "sh",
            vec!["-c".to_string(), script.to_string()],
            Some(30_000),
            None,
        );
        spec.env = env
            .iter()
            .map(|(k, v)| ((*k).to_string(), (*v).to_string()))
            .collect();
        spawn_and_wait(&spec, dir.path(), None)
    }

    #[test]
    fn run_tests_children_get_bounded_cargo_jobs_unless_the_caller_set_them() {
        let expected = cargo_build_jobs(
            None,
            std::env::var("CARGO_BUILD_JOBS").ok().as_deref(),
            std::env::var("SACE_CARGO_JOBS").ok().as_deref(),
            std::thread::available_parallelism().map_or(1, std::num::NonZeroUsize::get),
        );
        let out = sh("printf %s \"$CARGO_BUILD_JOBS\"", &[]).unwrap();
        assert!(out.success, "{}", out.stderr);
        assert_eq!(out.stdout, expected);
        let out = sh(
            "printf %s \"$CARGO_BUILD_JOBS\"",
            &[("CARGO_BUILD_JOBS", "3")],
        )
        .unwrap();
        assert_eq!(out.stdout, "3", "an explicit CARGO_BUILD_JOBS is preserved");
    }

    #[test]
    fn inherited_cargo_config_survives_while_build_metadata_and_tokens_are_scrubbed() {
        const MARKER: &str = "SACE_TEST_CARGO_ENV_CHILD";
        if std::env::var_os(MARKER).is_none() {
            let result = sace_host::command(std::env::current_exe().unwrap())
                .args([
                    "--exact",
                    "test_runner::build_budget_spawn_tests::inherited_cargo_config_survives_while_build_metadata_and_tokens_are_scrubbed",
                ])
                .env(MARKER, "1")
                .env("CARGO_HTTP_PROXY", "http://proxy.invalid")
                .env("CARGO_REGISTRIES_FOO_INDEX", "https://registry.invalid")
                .env("CARGO_NET_OFFLINE", "true")
                .env("CARGO_PKG_VERSION", "0.0.0")
                .env("CARGO_REGISTRY_TOKEN", "fake-token")
                .env("CARGO_REGISTRIES_FOO_TOKEN", "fake-other-token")
                .output()
                .unwrap();
            let report = String::from_utf8_lossy(&result.stdout);
            assert!(
                result.status.success() && report.contains("1 passed"),
                "{report}"
            );
            return;
        }
        let out = sh(
            concat!(
                "printf '%s\\n' ",
                "\"$CARGO_HTTP_PROXY\" \"$CARGO_REGISTRIES_FOO_INDEX\" \"$CARGO_NET_OFFLINE\" ",
                "\"$CARGO_PKG_VERSION\" \"$CARGO_REGISTRY_TOKEN\" \"$CARGO_REGISTRIES_FOO_TOKEN\""
            ),
            &[],
        )
        .unwrap();
        assert!(out.success, "{}", out.stderr);
        assert_eq!(
            out.stdout,
            "http://proxy.invalid\nhttps://registry.invalid\ntrue\n\n\n\n"
        );
    }

    #[test]
    fn caller_cargo_environment_survives_the_build_environment_scrub() {
        let out = sh(
            concat!(
                "printf '%s\\n' ",
                "\"$CARGO_HTTP_PROXY\" \"$CARGO_REGISTRIES_FOO_INDEX\" \"$CARGO_MANIFEST_DIR\""
            ),
            &[
                ("CARGO_HTTP_PROXY", "http://proxy.invalid"),
                ("CARGO_REGISTRIES_FOO_INDEX", "https://registry.invalid"),
                ("CARGO_MANIFEST_DIR", "/explicit-manifest"),
            ],
        )
        .unwrap();
        assert!(out.success, "{}", out.stderr);
        assert_eq!(
            out.stdout,
            "http://proxy.invalid\nhttps://registry.invalid\n/explicit-manifest\n"
        );
    }

    #[test]
    fn niceness_wrapper_comes_from_the_host_path() {
        use std::os::unix::fs::PermissionsExt as _;

        const MARKER: &str = "SACE_TEST_NICE_PATH_CHILD";
        if std::env::var_os(MARKER).is_some() {
            let dir = ScratchDir::create().unwrap();
            let spec = TestRunSpec::new(
                "/bin/sh",
                vec!["-c".to_string(), "echo child".to_string()],
                Some(30_000),
                None,
            );
            let out = spawn_and_wait(&spec, dir.path(), None).unwrap();
            assert!(out.success, "{}", out.stderr);
            assert_eq!(out.stdout, "path-nice\nchild\n");
            return;
        }

        let bin = ScratchDir::create().unwrap();
        let nice = bin.path().join("nice");
        std::fs::write(&nice, "#!/bin/sh\necho path-nice\nshift 2\nexec \"$@\"\n").unwrap();
        std::fs::set_permissions(&nice, std::fs::Permissions::from_mode(0o755)).unwrap();
        let child = sace_host::command(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "test_runner::build_budget_spawn_tests::niceness_wrapper_comes_from_the_host_path",
            ])
            .env(MARKER, "1")
            .env("PATH", bin.path())
            .env("SACE_BUILD_NICE", "10")
            .output()
            .unwrap();
        let report = String::from_utf8_lossy(&child.stdout);
        assert!(
            child.status.success() && report.contains("1 passed"),
            "{report}"
        );
    }

    #[test]
    fn niced_children_keep_exit_codes_and_output_and_run_at_lower_priority() {
        let out = sh("echo out; echo err >&2; exit 7", &[]).unwrap();
        assert!(!out.success);
        assert_eq!(out.exit_code, Some(7));
        assert_eq!(out.stdout, "out\n");
        assert_eq!(out.stderr, "err\n");
        let parent = sace_host::command("sh")
            .args(["-c", "ps -o nice= -p $$"])
            .output()
            .unwrap();
        let base: i64 = String::from_utf8_lossy(&parent.stdout)
            .trim()
            .parse()
            .unwrap();
        let child = sh("ps -o nice= -p $$", &[]).unwrap();
        let level: i64 = child.stdout.trim().parse().unwrap();
        let bump = match build_niceness(std::env::var("SACE_BUILD_NICE").ok().as_deref()) {
            Some(n) if sace_host::resolve_program(super::NICE_BIN, None).is_some() => i64::from(n),
            _ => 0,
        };
        let max_nice = if cfg!(target_os = "macos") { 20 } else { 19 };
        assert_eq!(level, (base + bump).min(max_nice));
    }
}

/// Upper bound of the opt-in `run_tests` timeout ceiling (`SACE_RUN_TESTS_MAX_TIMEOUT_MS`): the
/// default ceiling stays [`MAX_TIMEOUT_MS`].
pub const HARD_MAX_TIMEOUT_MS: u64 = 3_600_000;

/// Default cap on untouched `repo_root` files one run places into its touched dirs (copied,
/// cloned and hard-linked); raise it with `SACE_RUN_TESTS_MAX_SCAFFOLD_FILES`.
pub const DEFAULT_MAX_SCAFFOLD_FILES: usize = 50_000;

/// Default cap on bytes one run copies into its touched dirs (copied + cloned, 512 MiB); raise it
/// with `SACE_RUN_TESTS_MAX_SCAFFOLD_BYTES`.
pub const DEFAULT_MAX_SCAFFOLD_BYTES: u64 = 512 * 1024 * 1024;

/// Upper bound of an opt-in `SACE_RUN_TESTS_MAX_SCAFFOLD_FILES`.
pub const HARD_MAX_SCAFFOLD_FILES: usize = 5_000_000;

/// Upper bound of an opt-in `SACE_RUN_TESTS_MAX_SCAFFOLD_BYTES` (64 GiB).
pub const HARD_MAX_SCAFFOLD_BYTES: u64 = 64 * 1024 * 1024 * 1024;

/// Per-run caps on the sparse overlay's scaffold: untouched `repo_root` files placed into touched
/// dirs. A run that would exceed either cap is refused (the scratch dir is removed) instead of
/// copying an unbounded slice of a monorepo.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ScaffoldCaps {
    /// Max files placed (copied + cloned + hard-linked).
    pub max_files: usize,
    /// Max bytes copied (copied + cloned; hard links cost no bytes).
    pub max_bytes: u64,
}

impl Default for ScaffoldCaps {
    fn default() -> Self {
        Self {
            max_files: DEFAULT_MAX_SCAFFOLD_FILES,
            max_bytes: DEFAULT_MAX_SCAFFOLD_BYTES,
        }
    }
}

/// `RUSTC_WRAPPER` policy for `run_tests` children (`SACE_RUSTC_WRAPPER`).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub enum RustcWrapper {
    /// Pass the server's own `RUSTC_WRAPPER` through unchanged (and re-export a
    /// `CARGO_BUILD_RUSTC_WRAPPER` the `CARGO_*` scrub would otherwise drop).
    #[default]
    Inherit,
    /// Build through this wrapper (e.g. `sccache`): a bare program name or an absolute path.
    Set(String),
    /// Build without any wrapper, even one the server inherited.
    Disable,
}

impl RustcWrapper {
    /// Parse `SACE_RUSTC_WRAPPER`: unset / empty inherits, `off` / `none` / `0` / `false`
    /// disables, a safe program ([`safe_rustc_wrapper`]) is used verbatim, anything else (a
    /// relative path, whitespace, control characters) is ignored and inherits.
    #[must_use]
    pub fn parse(raw: Option<&str>) -> Self {
        let Some(value) = raw.map(str::trim).filter(|v| !v.is_empty()) else {
            return Self::Inherit;
        };
        if matches!(
            value.to_ascii_lowercase().as_str(),
            "off" | "none" | "0" | "false"
        ) {
            Self::Disable
        } else if safe_rustc_wrapper(value) {
            Self::Set(value.to_string())
        } else {
            Self::Inherit
        }
    }
}

/// Operator knobs every `run_tests` run honours, read from the environment
/// ([`TestRunConfig::from_env`]); the defaults are the conservative built-in bounds.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TestRunConfig {
    /// Scaffold caps (`SACE_RUN_TESTS_MAX_SCAFFOLD_FILES` / `SACE_RUN_TESTS_MAX_SCAFFOLD_BYTES`).
    pub scaffold: ScaffoldCaps,
    /// Ceiling for a requested `timeout_ms` (`SACE_RUN_TESTS_MAX_TIMEOUT_MS`, clamped to
    /// `MIN_TIMEOUT_MS..=HARD_MAX_TIMEOUT_MS`; default [`MAX_TIMEOUT_MS`]).
    pub max_timeout_ms: u64,
    /// Timeout applied when a caller omits `timeout_ms` (`SACE_RUN_TESTS_DEFAULT_TIMEOUT_MS`;
    /// default [`DEFAULT_TIMEOUT_MS`]); a spec always clamps it to `MIN_TIMEOUT_MS..=` the
    /// ceiling, so it can never exceed `max_timeout_ms`.
    pub default_timeout_ms: u64,
    /// `RUSTC_WRAPPER` policy (`SACE_RUSTC_WRAPPER`).
    pub rustc_wrapper: RustcWrapper,
}

impl Default for TestRunConfig {
    fn default() -> Self {
        Self {
            scaffold: ScaffoldCaps::default(),
            max_timeout_ms: MAX_TIMEOUT_MS,
            default_timeout_ms: DEFAULT_TIMEOUT_MS,
            rustc_wrapper: RustcWrapper::Inherit,
        }
    }
}

impl TestRunConfig {
    /// Read the knobs from the process environment (see [`TestRunConfig::from_lookup`]).
    #[must_use]
    pub fn from_env() -> Self {
        Self::from_lookup(|key| std::env::var(key).ok())
    }

    /// Read the knobs through `get`: unset, empty, zero or unparsable values keep the
    /// conservative default; numbers may use `_` separators and are clamped to the hard bounds
    /// ([`HARD_MAX_SCAFFOLD_FILES`], [`HARD_MAX_SCAFFOLD_BYTES`], [`HARD_MAX_TIMEOUT_MS`]).
    #[must_use]
    pub fn from_lookup(get: impl Fn(&str) -> Option<String>) -> Self {
        let defaults = Self::default();
        let num = |key: &str| {
            get(key)
                .and_then(|v| v.trim().replace('_', "").parse::<u64>().ok())
                .filter(|n| *n > 0)
        };
        let max_files =
            num("SACE_RUN_TESTS_MAX_SCAFFOLD_FILES").map_or(defaults.scaffold.max_files, |n| {
                usize::try_from(n)
                    .unwrap_or(usize::MAX)
                    .min(HARD_MAX_SCAFFOLD_FILES)
            });
        let max_bytes = num("SACE_RUN_TESTS_MAX_SCAFFOLD_BYTES")
            .map_or(defaults.scaffold.max_bytes, |n| {
                n.min(HARD_MAX_SCAFFOLD_BYTES)
            });
        let max_timeout_ms = num("SACE_RUN_TESTS_MAX_TIMEOUT_MS")
            .map_or(defaults.max_timeout_ms, |n| {
                n.clamp(MIN_TIMEOUT_MS, HARD_MAX_TIMEOUT_MS)
            });
        // Honoured when a caller omits `timeout_ms`, so a raised ceiling is actually usable
        // without every agent passing `timeout_ms` (#97); never above the ceiling.
        let default_timeout_ms = num("SACE_RUN_TESTS_DEFAULT_TIMEOUT_MS")
            .map_or(defaults.default_timeout_ms, |n| {
                n.clamp(MIN_TIMEOUT_MS, max_timeout_ms)
            });
        Self {
            scaffold: ScaffoldCaps {
                max_files,
                max_bytes,
            },
            max_timeout_ms,
            default_timeout_ms,
            rustc_wrapper: RustcWrapper::parse(get("SACE_RUSTC_WRAPPER").as_deref()),
        }
    }
}

/// The default isolated target dir of `repo_root` for process `pid`:
/// `<temp>/sace-test-target/<sha256(repo_root)[..16]>-p<pid>`.
#[must_use]
pub fn per_process_target_dir(repo_root: Option<&Path>, pid: u32) -> PathBuf {
    let key = repo_root.map_or_else(
        || "no-repo-root".to_string(),
        |r| r.to_string_lossy().to_string(),
    );
    let hash = sace_model::sha256_hex(key.as_bytes());
    let short = hash.get(..16).unwrap_or(hash.as_str());
    std::env::temp_dir()
        .join("sace-test-target")
        .join(format!("{short}-p{pid}"))
}

/// A configured warm `CARGO_TARGET_DIR` (`raw`, e.g. `SACE_CARGO_TARGET_DIR`) when it is safe to
/// build into: non-empty and [`target_dir_outside_repo`]. `None` (fall back to the isolated
/// default) otherwise, so a misconfigured value can never point builds into `repo_root`.
#[must_use]
pub fn warm_cargo_target_dir(
    raw: Option<&std::ffi::OsStr>,
    repo_root: Option<&Path>,
) -> Option<PathBuf> {
    let dir = PathBuf::from(raw.filter(|d| !d.is_empty())?);
    target_dir_outside_repo(&dir, repo_root).then_some(dir)
}

/// `true` when `dir` is absolute, has no `..` component and lies outside `repo_root`, both
/// lexically and after resolving symlinks (its nearest existing ancestor is canonicalized, so an
/// alias that resolves into `repo_root` is refused too). Always `true` without a `repo_root`
/// for an absolute, `..`-free `dir`.
#[must_use]
pub fn target_dir_outside_repo(dir: &Path, repo_root: Option<&Path>) -> bool {
    if !dir.is_absolute()
        || dir
            .components()
            .any(|c| matches!(c, std::path::Component::ParentDir))
    {
        return false;
    }
    let Some(root) = repo_root else {
        return true;
    };
    if dir.starts_with(root) {
        return false;
    }
    let root_real = fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
    let dir_real = dir
        .ancestors()
        .find_map(|a| {
            let rest = dir.strip_prefix(a).ok()?;
            fs::canonicalize(a).ok().map(|real| real.join(rest))
        })
        .unwrap_or_else(|| dir.to_path_buf());
    !dir_real.starts_with(&root_real)
}

/// `true` when `value` is a safe `RUSTC_WRAPPER`: one program (no whitespace, control characters
/// or leading `-`) that is either a bare name resolved through `PATH` (`sccache`) or an absolute,
/// `..`-free path. A relative path is refused: it would resolve inside the scratch workspace,
/// i.e. against snapshot content.
#[must_use]
pub fn safe_rustc_wrapper(value: &str) -> bool {
    if value.is_empty()
        || value.starts_with('-')
        || value.chars().any(|c| c.is_whitespace() || c.is_control())
    {
        return false;
    }
    let path = Path::new(value);
    if !value.contains(['/', '\\']) {
        return true;
    }
    path.is_absolute()
        && !path
            .components()
            .any(|c| matches!(c, std::path::Component::ParentDir))
}

/// What [`spawn_and_wait`] does to a child's `RUSTC_WRAPPER` ([`rustc_wrapper_action`]).
#[derive(Debug, Clone, PartialEq, Eq)]
enum WrapperAction {
    /// Leave the child's environment as is (inherited or spec-provided value passes through).
    Keep,
    /// Set `RUSTC_WRAPPER` to this program.
    Set(String),
    /// Remove any inherited `RUSTC_WRAPPER`.
    Remove,
}

/// `RUSTC_WRAPPER` for a `run_tests` child: the spec's own value always wins (already applied);
/// else the configured policy ([`RustcWrapper::Set`] / [`RustcWrapper::Disable`]); else
/// ([`RustcWrapper::Inherit`]) an inherited `RUSTC_WRAPPER` passes through untouched and an
/// inherited `CARGO_BUILD_RUSTC_WRAPPER` (dropped by the `CARGO_*` scrub) is re-exported as
/// `RUSTC_WRAPPER` when [`safe_rustc_wrapper`] accepts it.
fn rustc_wrapper_action(
    config: &RustcWrapper,
    from_spec: Option<&str>,
    inherited: Option<&str>,
    inherited_build: Option<&str>,
) -> WrapperAction {
    if from_spec.is_some_and(|v| !v.trim().is_empty()) {
        return WrapperAction::Keep;
    }
    match config {
        RustcWrapper::Set(w) => WrapperAction::Set(w.clone()),
        RustcWrapper::Disable => WrapperAction::Remove,
        RustcWrapper::Inherit => {
            if inherited.is_some_and(|v| !v.trim().is_empty()) {
                return WrapperAction::Keep;
            }
            inherited_build
                .map(str::trim)
                .filter(|v| safe_rustc_wrapper(v))
                .map_or(WrapperAction::Keep, |v| WrapperAction::Set(v.to_string()))
        }
    }
}

// Warm `CARGO_TARGET_DIR`, `RUSTC_WRAPPER` pass-through and scaffold caps (Unix: `sh`, symlinks).
#[cfg(all(test, unix))]
mod warm_target_and_caps_tests {
    use super::{
        DEFAULT_MAX_SCAFFOLD_BYTES, DEFAULT_MAX_SCAFFOLD_FILES, DEFAULT_TIMEOUT_MS,
        HARD_MAX_SCAFFOLD_BYTES, HARD_MAX_SCAFFOLD_FILES, HARD_MAX_TIMEOUT_MS, MAX_TIMEOUT_MS,
        MIN_TIMEOUT_MS, Overlay, RustcWrapper, ScaffoldCaps, ScratchDir, TestRunConfig,
        TestRunSpec, WrapperAction, cargo_target_dir, per_process_target_dir, rustc_wrapper_action,
        safe_rustc_wrapper, spawn_and_wait, target_dir_outside_repo, warm_cargo_target_dir,
    };
    use std::collections::{BTreeMap, BTreeSet};
    use std::ffi::OsStr;
    use std::fs;

    fn config_of(pairs: &[(&str, &str)]) -> TestRunConfig {
        let map: BTreeMap<String, String> = pairs
            .iter()
            .map(|(k, v)| ((*k).to_string(), (*v).to_string()))
            .collect();
        TestRunConfig::from_lookup(|key| map.get(key).cloned())
    }

    fn sh_spec(config: TestRunConfig, script: &str) -> TestRunSpec {
        TestRunSpec::configured(
            config,
            "sh",
            vec!["-c".to_string(), script.to_string()],
            Some(30_000),
            None,
        )
    }

    #[test]
    fn config_defaults_are_conservative_and_env_overrides_are_clamped() {
        let defaults = config_of(&[]);
        assert_eq!(defaults, TestRunConfig::default());
        assert_eq!(defaults.scaffold.max_files, 50_000);
        assert_eq!(defaults.scaffold.max_bytes, 512 * 1024 * 1024);
        assert_eq!(defaults.max_timeout_ms, 300_000);
        assert_eq!(defaults.rustc_wrapper, RustcWrapper::Inherit);

        let raised = config_of(&[
            ("SACE_RUN_TESTS_MAX_SCAFFOLD_FILES", "200_000"),
            ("SACE_RUN_TESTS_MAX_SCAFFOLD_BYTES", " 2147483648 "),
            ("SACE_RUN_TESTS_MAX_TIMEOUT_MS", "900000"),
            ("SACE_RUSTC_WRAPPER", "sccache"),
        ]);
        assert_eq!(
            raised.scaffold,
            ScaffoldCaps {
                max_files: 200_000,
                max_bytes: 2_147_483_648,
            }
        );
        assert_eq!(raised.max_timeout_ms, 900_000);
        assert_eq!(
            raised.rustc_wrapper,
            RustcWrapper::Set("sccache".to_string())
        );

        let huge = config_of(&[
            ("SACE_RUN_TESTS_MAX_SCAFFOLD_FILES", "18446744073709551615"),
            ("SACE_RUN_TESTS_MAX_SCAFFOLD_BYTES", "18446744073709551615"),
            ("SACE_RUN_TESTS_MAX_TIMEOUT_MS", "99999999999"),
        ]);
        assert_eq!(huge.scaffold.max_files, HARD_MAX_SCAFFOLD_FILES);
        assert_eq!(huge.scaffold.max_bytes, HARD_MAX_SCAFFOLD_BYTES);
        assert_eq!(huge.max_timeout_ms, HARD_MAX_TIMEOUT_MS);

        let junk = config_of(&[
            ("SACE_RUN_TESTS_MAX_SCAFFOLD_FILES", "lots"),
            ("SACE_RUN_TESTS_MAX_SCAFFOLD_BYTES", "0"),
            ("SACE_RUN_TESTS_MAX_TIMEOUT_MS", "-5"),
            ("SACE_RUSTC_WRAPPER", "./evil"),
        ]);
        assert_eq!(junk, TestRunConfig::default());
        assert_eq!(
            config_of(&[("SACE_RUN_TESTS_MAX_TIMEOUT_MS", "10")]).max_timeout_ms,
            MIN_TIMEOUT_MS
        );
    }

    #[test]
    fn the_timeout_ceiling_is_opt_in_and_always_clamped() {
        let spec = |config: TestRunConfig, timeout: Option<u64>| {
            TestRunSpec::configured(config, "true", Vec::new(), timeout, None).timeout_ms
        };
        assert_eq!(spec(TestRunConfig::default(), None), DEFAULT_TIMEOUT_MS);
        assert_eq!(
            spec(TestRunConfig::default(), Some(3_600_000)),
            MAX_TIMEOUT_MS
        );
        let raised = TestRunConfig {
            max_timeout_ms: 1_200_000,
            ..TestRunConfig::default()
        };
        assert_eq!(spec(raised.clone(), Some(900_000)), 900_000);
        assert_eq!(spec(raised, Some(u64::MAX)), 1_200_000);
        // A hand-built config past the hard bound (or below the floor) is still clamped.
        let wild = TestRunConfig {
            max_timeout_ms: u64::MAX,
            ..TestRunConfig::default()
        };
        assert_eq!(spec(wild, Some(u64::MAX)), HARD_MAX_TIMEOUT_MS);
        let tiny = TestRunConfig {
            max_timeout_ms: 0,
            ..TestRunConfig::default()
        };
        assert_eq!(spec(tiny, Some(5_000)), MIN_TIMEOUT_MS);
    }

    #[test]
    fn an_omitted_timeout_uses_the_configured_default_never_above_the_ceiling() {
        let spec = |config: TestRunConfig, timeout: Option<u64>| {
            TestRunSpec::configured(config, "true", Vec::new(), timeout, None).timeout_ms
        };
        assert_eq!(config_of(&[]).default_timeout_ms, DEFAULT_TIMEOUT_MS);
        // A raised ceiling plus a raised default: callers omitting `timeout_ms` get it (#97).
        let raised = config_of(&[
            ("SACE_RUN_TESTS_MAX_TIMEOUT_MS", "1_800_000"),
            ("SACE_RUN_TESTS_DEFAULT_TIMEOUT_MS", "900000"),
        ]);
        assert_eq!(raised.default_timeout_ms, 900_000);
        assert_eq!(spec(raised.clone(), None), 900_000);
        // An explicit `timeout_ms` still wins.
        assert_eq!(spec(raised, Some(5_000)), 5_000);
        // Clamped to the ceiling (default or raised) and to the floor; junk keeps the default.
        let over = config_of(&[("SACE_RUN_TESTS_DEFAULT_TIMEOUT_MS", "900000")]);
        assert_eq!(over.default_timeout_ms, MAX_TIMEOUT_MS);
        assert_eq!(spec(over, None), MAX_TIMEOUT_MS);
        assert_eq!(
            config_of(&[("SACE_RUN_TESTS_DEFAULT_TIMEOUT_MS", "10")]).default_timeout_ms,
            MIN_TIMEOUT_MS
        );
        for junk in ["", "0", "-1", "soon"] {
            assert_eq!(
                config_of(&[("SACE_RUN_TESTS_DEFAULT_TIMEOUT_MS", junk)]),
                TestRunConfig::default(),
                "{junk:?}"
            );
        }
        // A hand-built default past the ceiling is still clamped by the spec.
        let wild = TestRunConfig {
            default_timeout_ms: u64::MAX,
            ..TestRunConfig::default()
        };
        assert_eq!(spec(wild, None), MAX_TIMEOUT_MS);
    }

    #[test]
    fn a_warm_target_dir_is_reused_across_runs_and_never_lands_in_repo_root() {
        let repo = ScratchDir::create().unwrap();
        let root = repo.path();
        let outside = ScratchDir::create().unwrap();
        let warm = outside.path().join("warm-target");

        // Accepted verbatim (not PID-scoped), so every process and restart reuses it.
        assert_eq!(
            warm_cargo_target_dir(Some(warm.as_os_str()), Some(root)),
            Some(warm.clone())
        );
        assert_ne!(
            per_process_target_dir(Some(root), 1),
            per_process_target_dir(Some(root), 2)
        );
        // Refused: unset / empty, relative, `..`, inside repo_root, or an alias resolving into it.
        assert_eq!(warm_cargo_target_dir(None, Some(root)), None);
        assert_eq!(
            warm_cargo_target_dir(Some(OsStr::new("")), Some(root)),
            None
        );
        assert_eq!(
            warm_cargo_target_dir(Some(OsStr::new("rel/target")), Some(root)),
            None
        );
        assert!(!target_dir_outside_repo(
            &outside.path().join("..").join("x"),
            Some(root)
        ));
        assert!(!target_dir_outside_repo(&root.join("target"), Some(root)));
        let alias = outside.path().join("alias");
        std::os::unix::fs::symlink(root, &alias).unwrap();
        assert!(!target_dir_outside_repo(&alias.join("target"), Some(root)));
        assert!(target_dir_outside_repo(&warm, None));

        // A spec CARGO_TARGET_DIR inside repo_root is ignored for the isolated default.
        let inside =
            TestRunSpec::configured(TestRunConfig::default(), "cargo", Vec::new(), None, None)
                .with_default_cargo_target_dir(&root.join("target"));
        let chosen = cargo_target_dir(&inside, Some(root));
        assert_ne!(chosen, root.join("target"));
        assert!(target_dir_outside_repo(&chosen, Some(root)));

        // Two runs from two different ephemeral workspaces build into the same warm dir: the
        // second one sees the first one's artifacts.
        let spec = sh_spec(
            TestRunConfig::default(),
            "mkdir -p \"$CARGO_TARGET_DIR\" && echo run >> \"$CARGO_TARGET_DIR/artifacts\" \
             && wc -l < \"$CARGO_TARGET_DIR/artifacts\"",
        )
        .with_default_cargo_target_dir(&warm);
        assert_eq!(cargo_target_dir(&spec, Some(root)), warm);
        for expected in ["1", "2"] {
            let ws = ScratchDir::create().unwrap();
            let out = spawn_and_wait(&spec, ws.path(), Some(root)).unwrap();
            assert!(out.success, "{}", out.stderr);
            assert_eq!(out.stdout.trim(), expected);
        }
        assert!(warm.join("artifacts").is_file());
        assert!(
            fs::read_dir(root).unwrap().next().is_none(),
            "repo_root must stay untouched"
        );
    }

    #[test]
    fn rustc_wrapper_passes_through_only_when_configured_and_safe() {
        let set = |w: &str| WrapperAction::Set(w.to_string());
        let sccache = RustcWrapper::Set("sccache".to_string());
        // The spec's own value always wins.
        assert_eq!(
            rustc_wrapper_action(&sccache, Some("/opt/mine"), None, None),
            WrapperAction::Keep
        );
        assert_eq!(
            rustc_wrapper_action(
                &RustcWrapper::Disable,
                Some("/opt/mine"),
                Some("sccache"),
                None
            ),
            WrapperAction::Keep
        );
        // The configured policy overrides whatever the server inherited.
        assert_eq!(
            rustc_wrapper_action(&sccache, None, Some("other"), None),
            set("sccache")
        );
        assert_eq!(
            rustc_wrapper_action(&RustcWrapper::Disable, None, Some("sccache"), None),
            WrapperAction::Remove
        );
        // Inherit: RUSTC_WRAPPER passes through; a scrubbed CARGO_BUILD_RUSTC_WRAPPER is
        // re-exported only when safe.
        assert_eq!(
            rustc_wrapper_action(&RustcWrapper::Inherit, None, Some("sccache"), Some("/x/y")),
            WrapperAction::Keep
        );
        assert_eq!(
            rustc_wrapper_action(
                &RustcWrapper::Inherit,
                None,
                None,
                Some(" /usr/bin/sccache ")
            ),
            set("/usr/bin/sccache")
        );
        assert_eq!(
            rustc_wrapper_action(&RustcWrapper::Inherit, None, None, Some("./evil")),
            WrapperAction::Keep
        );
        assert_eq!(
            rustc_wrapper_action(&RustcWrapper::Inherit, None, Some(""), None),
            WrapperAction::Keep
        );
        for ok in ["sccache", "/usr/local/bin/sccache"] {
            assert!(safe_rustc_wrapper(ok), "{ok:?}");
        }
        for bad in [
            "",
            "./sccache",
            "bin/sccache",
            "/opt/../tmp/x",
            "sccache --flag",
            "-x",
            "a\tb",
            "/a/b\n",
        ] {
            assert!(!safe_rustc_wrapper(bad), "{bad:?}");
        }
        assert_eq!(RustcWrapper::parse(Some("OFF")), RustcWrapper::Disable);
        assert_eq!(RustcWrapper::parse(Some("  ")), RustcWrapper::Inherit);
        assert_eq!(RustcWrapper::parse(Some("../x")), RustcWrapper::Inherit);

        // End to end: the child sees the configured wrapper, none when disabled, and the
        // spec's own value over both.
        let ws = ScratchDir::create().unwrap();
        let probe = "printf %s \"${RUSTC_WRAPPER-unset}\"";
        let cfg = |w: RustcWrapper| TestRunConfig {
            rustc_wrapper: w,
            ..TestRunConfig::default()
        };
        let out = spawn_and_wait(&sh_spec(cfg(sccache.clone()), probe), ws.path(), None).unwrap();
        assert_eq!(out.stdout, "sccache");
        let out =
            spawn_and_wait(&sh_spec(cfg(RustcWrapper::Disable), probe), ws.path(), None).unwrap();
        assert_eq!(out.stdout, "unset");
        let mut explicit = sh_spec(cfg(sccache), probe);
        explicit
            .env
            .push(("RUSTC_WRAPPER".to_string(), "/opt/mine".to_string()));
        let out = spawn_and_wait(&explicit, ws.path(), None).unwrap();
        assert_eq!(out.stdout, "/opt/mine");
    }

    #[test]
    fn scaffold_caps_refuse_oversized_overlays_and_keep_repo_root_intact() {
        let repo = ScratchDir::create().unwrap();
        let root = repo.path();
        let files = [("a.txt", "aaaa"), ("b.txt", "bbbb"), ("c.txt", "cccc")];
        for (name, body) in files {
            fs::write(root.join(name), body).unwrap();
        }
        let touched: BTreeSet<String> = [String::new()].into();
        let none: BTreeSet<&str> = BTreeSet::new();
        let walk = |caps: ScaffoldCaps| -> Result<usize, String> {
            let ws = ScratchDir::create()?;
            let mut overlay = Overlay {
                caps,
                ..Overlay::default()
            };
            overlay.walk(root, "", ws.path(), &touched, &none, &none)?;
            Ok(overlay.copied_files)
        };
        assert_eq!(walk(ScaffoldCaps::default()), Ok(3));
        assert_eq!(
            walk(ScaffoldCaps {
                max_files: 3,
                max_bytes: 12,
            }),
            Ok(3)
        );
        let too_many = walk(ScaffoldCaps {
            max_files: 2,
            max_bytes: DEFAULT_MAX_SCAFFOLD_BYTES,
        })
        .unwrap_err();
        assert!(
            too_many.contains("SACE_RUN_TESTS_MAX_SCAFFOLD_FILES"),
            "{too_many}"
        );
        let too_big = walk(ScaffoldCaps {
            max_files: DEFAULT_MAX_SCAFFOLD_FILES,
            max_bytes: 11,
        })
        .unwrap_err();
        assert!(
            too_big.contains("SACE_RUN_TESTS_MAX_SCAFFOLD_BYTES"),
            "{too_big}"
        );
        for (name, body) in files {
            assert_eq!(fs::read_to_string(root.join(name)).unwrap(), body);
        }
    }
}

// `run_tests` children never inherit `SACE_*` or well-known host secrets (#97) (Unix: `sh`).
#[cfg(all(test, unix))]
mod secret_env_tests {
    use super::{
        ScratchDir, TestRunConfig, TestRunSpec, is_secret_env_key, secret_env_to_scrub,
        spawn_and_wait,
    };

    fn sh_spec(script: &str) -> TestRunSpec {
        TestRunSpec::configured(
            TestRunConfig::default(),
            "sh",
            vec!["-c".to_string(), script.to_string()],
            Some(30_000),
            None,
        )
    }

    #[test]
    fn sace_and_host_secrets_are_classified_case_insensitively() {
        for secret in [
            "SACE_TOKEN",
            "SACE_ADMIN_TOKEN",
            "SACE_SESSION_KEY",
            "SACE_RUN_TESTS_MAX_TIMEOUT_MS",
            "sace_token",
            "GITHUB_TOKEN",
            "GH_TOKEN",
            "gh_token",
            "ANTHROPIC_API_KEY",
            "OPENAI_API_KEY",
            "AWS_SECRET_ACCESS_KEY",
            "AWS_SESSION_TOKEN",
        ] {
            assert!(is_secret_env_key(secret), "{secret}");
        }
        for plain in [
            "PATH",
            "HOME",
            "CARGO_HOME",
            "RUSTC_WRAPPER",
            "AWS_REGION",
            "MY_SACE_TOKEN",
            "SACE",
            "GITHUB_ACTIONS",
        ] {
            assert!(!is_secret_env_key(plain), "{plain}");
        }
    }

    #[test]
    fn scrub_list_keeps_explicit_spec_env_and_plain_vars() {
        let mut spec = sh_spec("true");
        spec.env
            .push(("SACE_EXPLICIT".to_string(), "1".to_string()));
        let inherited = [
            "SACE_TOKEN",
            "SACE_EXPLICIT",
            "GITHUB_TOKEN",
            "PATH",
            "HOME",
        ]
        .map(String::from);
        assert_eq!(
            secret_env_to_scrub(inherited, &spec),
            vec!["SACE_TOKEN".to_string(), "GITHUB_TOKEN".to_string()]
        );
    }

    #[test]
    fn the_child_environment_carries_no_sace_vars_except_explicit_ones() {
        let ws = ScratchDir::create().unwrap();
        // Whatever this test process inherited, the child sees no `SACE_*` but the one the
        // spec passes explicitly.
        let mut spec = sh_spec("env | grep '^SACE_' || true");
        spec.env
            .push(("SACE_PROBE".to_string(), "kept".to_string()));
        let out = spawn_and_wait(&spec, ws.path(), None).unwrap();
        assert!(out.success, "{}", out.stderr);
        assert_eq!(out.stdout.trim(), "SACE_PROBE=kept");
    }
}

#[cfg(test)]
mod go_runner_tests {
    #[cfg(unix)]
    use super::go_env_overrides;
    use super::{TestRunSpec, apply_impact_plan, isolated_go_dir, test_runner_kind};
    use crate::runner_impact::runner_filter_args;
    use crate::runner_impact::{ImpactTestPlan, ImpactedTest};
    use std::collections::{BTreeMap, BTreeSet};
    #[cfg(unix)]
    use std::ffi::OsString;
    use std::path::Path;
    #[cfg(unix)]
    use std::path::PathBuf;

    fn spec(command: &str, args: &[&str]) -> TestRunSpec {
        TestRunSpec::new(
            command,
            args.iter().map(ToString::to_string).collect(),
            None,
            None,
        )
    }

    /// A non-fallback plan selecting `(runner, name)` tests, with the engine's own filters.
    fn plan(tests: &[(&str, &str)]) -> ImpactTestPlan {
        let mut plan = ImpactTestPlan {
            visited_symbols: 3,
            ..ImpactTestPlan::default()
        };
        let mut by_runner: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for (runner, name) in tests {
            plan.tests.push(ImpactedTest {
                symbol_id: format!("sym_{name}"),
                name: (*name).to_string(),
                kind: "function".to_string(),
                language: "go".to_string(),
                container_id: "ctr_math_test".to_string(),
                path: "pkg/math/add_test.go".to_string(),
                runner: (*runner).to_string(),
                filters: vec![(*name).to_string()],
                depth: 1,
            });
            by_runner
                .entry((*runner).to_string())
                .or_default()
                .insert((*name).to_string());
        }
        plan.suggested_filters = by_runner
            .iter()
            .map(|(r, n)| (r.clone(), runner_filter_args(r, n)))
            .collect();
        plan
    }

    #[test]
    fn go_test_is_a_recognized_runner_but_other_go_subcommands_are_not() {
        assert_eq!(
            test_runner_kind(&spec("go", &["test", "./..."])),
            Some("go")
        );
        assert_eq!(
            test_runner_kind(&spec("/usr/local/go/bin/go", &["test", "-v", "./pkg/..."])),
            Some("go")
        );
        assert_eq!(test_runner_kind(&spec("go", &["build", "./..."])), None);
        assert_eq!(test_runner_kind(&spec("go", &["vet", "./..."])), None);
        assert_eq!(test_runner_kind(&spec("go", &[])), None);
    }

    #[test]
    fn impacted_go_tests_append_one_anchored_run_filter() {
        let p = plan(&[("go", "TestB"), ("go", "TestA"), ("cargo", "rust_only")]);
        let (narrowed, run) = apply_impact_plan(spec("go", &["test", "./..."]), &p);
        assert_eq!(narrowed.args, ["test", "./...", "-run", "^(TestA|TestB)$"]);
        assert_eq!(
            run.tests,
            Some(vec!["TestA".to_string(), "TestB".to_string()])
        );
        assert!(
            run.note.unwrap_or_default().contains("impacted `go` test"),
            "narrowed note"
        );
    }

    #[test]
    fn the_run_filter_goes_before_test_binary_args() {
        let p = plan(&[("go", "FuzzParse")]);
        let (narrowed, _) = apply_impact_plan(
            spec("go", &["test", "./...", "-args", "-run", "binary-flag"]),
            &p,
        );
        assert_eq!(
            narrowed.args,
            [
                "test",
                "./...",
                "-run",
                "^(FuzzParse)$",
                "-args",
                "-run",
                "binary-flag"
            ]
        );
    }

    #[test]
    fn a_callers_own_run_selection_or_no_go_tests_keeps_the_full_command() {
        let p = plan(&[("go", "TestA")]);
        for args in [
            &["test", "-run", "TestX", "./..."][..],
            &["test", "-run=TestX", "./..."][..],
            &["test", "--run=TestX", "./..."][..],
        ] {
            let (kept, run) = apply_impact_plan(spec("go", args), &p);
            assert_eq!(kept.args, args);
            assert!(run.tests.is_none());
            assert!(
                run.note.unwrap_or_default().contains("its own `-run`"),
                "{args:?}"
            );
        }
        let rust_only = plan(&[("cargo", "rust_only")]);
        let (kept, run) = apply_impact_plan(spec("go", &["test", "./..."]), &rust_only);
        assert_eq!(kept.args, ["test", "./..."]);
        assert!(
            run.note
                .unwrap_or_default()
                .contains("no impacted `go` tests")
        );
        let fell_back = ImpactTestPlan {
            fallback_to_full: true,
            fallback_reason: Some("touched `go.mod`".to_string()),
            ..p
        };
        let (kept, run) = apply_impact_plan(spec("go", &["test", "./..."]), &fell_back);
        assert_eq!(kept.args, ["test", "./..."]);
        assert!(run.note.unwrap_or_default().contains("go.mod"));
    }

    // The cache tests below use `/`-rooted paths and `:`-separated `GOPATH` lists (Unix only).
    #[cfg(unix)]
    fn env(pairs: &[(&str, &str)]) -> impl Fn(&str) -> Option<OsString> {
        let map: BTreeMap<String, OsString> = pairs
            .iter()
            .map(|(k, v)| ((*k).to_string(), OsString::from(v)))
            .collect();
        move |k: &str| map.get(k).cloned()
    }

    #[cfg(unix)]
    fn keys(overrides: &[(&'static str, PathBuf)]) -> Vec<&'static str> {
        overrides.iter().map(|(k, _)| *k).collect()
    }

    #[test]
    #[cfg(unix)]
    fn go_caches_outside_repo_root_are_preserved_untouched() {
        let root = Path::new("/nonexistent-sace/repo");
        let inherited = env(&[
            ("HOME", "/nonexistent-sace/home"),
            ("GOPATH", "/nonexistent-sace/home/go"),
            ("GOMODCACHE", "/nonexistent-sace/home/go/pkg/mod"),
            ("GOCACHE", "/nonexistent-sace/cache/go-build"),
        ]);
        let s = spec("go", &["test", "./..."]);
        assert!(go_env_overrides(&s, Some(root), &inherited).is_empty());
        // Unset: Go's HOME-based defaults are outside repo_root too.
        let home_only = env(&[("HOME", "/nonexistent-sace/home")]);
        assert!(go_env_overrides(&s, Some(root), &home_only).is_empty());
        // No repo_root: nothing to protect.
        let inside = env(&[("GOCACHE", "/nonexistent-sace/repo/.gocache")]);
        assert!(go_env_overrides(&s, None, &inside).is_empty());
    }

    #[test]
    #[cfg(unix)]
    fn go_caches_inside_repo_root_are_redirected_outside_it() {
        let root = Path::new("/nonexistent-sace/repo");
        let s = spec("go", &["test", "./..."]);
        let inherited = env(&[
            ("HOME", "/nonexistent-sace/home"),
            (
                "GOPATH",
                "/nonexistent-sace/other:/nonexistent-sace/repo/.gopath",
            ),
            ("GOMODCACHE", "/nonexistent-sace/home/go/pkg/mod"),
            ("GOCACHE", "/nonexistent-sace/repo/.cache/go-build"),
        ]);
        let out = go_env_overrides(&s, Some(root), &inherited);
        assert_eq!(keys(&out), ["GOPATH", "GOCACHE"]);
        for (key, dir) in &out {
            assert_eq!(dir, &isolated_go_dir(Some(root), key));
            assert!(!dir.starts_with(root), "{}", dir.display());
        }
        // HOME inside repo_root: every unset default would land there.
        let home_inside = env(&[("HOME", "/nonexistent-sace/repo/home")]);
        assert_eq!(
            keys(&go_env_overrides(&s, Some(root), &home_inside)),
            ["GOPATH", "GOMODCACHE", "GOCACHE"]
        );
        // Unset GOMODCACHE follows a GOPATH inside repo_root; relative values count as inside.
        let gopath_inside = env(&[
            ("HOME", "/nonexistent-sace/home"),
            ("GOPATH", "/nonexistent-sace/repo/go"),
            ("GOCACHE", "relative/cache"),
        ]);
        assert_eq!(
            keys(&go_env_overrides(&s, Some(root), &gopath_inside)),
            ["GOPATH", "GOMODCACHE", "GOCACHE"]
        );
        // `GOCACHE=off` names no directory.
        let off = env(&[("HOME", "/nonexistent-sace/home"), ("GOCACHE", "off")]);
        assert!(go_env_overrides(&s, Some(root), &off).is_empty());
    }

    #[test]
    #[cfg(unix)]
    fn go_cache_dirs_the_spec_sets_itself_are_never_overridden() {
        let root = Path::new("/nonexistent-sace/repo");
        let mut s = spec("go", &["test", "./..."]);
        s.env = vec![(
            "GOCACHE".to_string(),
            "/nonexistent-sace/repo/.gocache".to_string(),
        )];
        let inherited = env(&[("HOME", "/nonexistent-sace/home")]);
        assert!(go_env_overrides(&s, Some(root), &inherited).is_empty());
    }

    #[test]
    fn isolated_go_dirs_are_per_repo_and_per_variable() {
        let a = Path::new("/nonexistent-sace/a");
        let b = Path::new("/nonexistent-sace/b");
        assert_ne!(
            isolated_go_dir(Some(a), "GOCACHE"),
            isolated_go_dir(Some(b), "GOCACHE")
        );
        assert_ne!(
            isolated_go_dir(Some(a), "GOCACHE"),
            isolated_go_dir(Some(a), "GOMODCACHE")
        );
        assert!(isolated_go_dir(Some(a), "GOPATH").starts_with(std::env::temp_dir()));
    }
}

#[cfg(test)]
mod quint_runner_tests {
    #[cfg(unix)]
    use super::{Overlay, ScratchDir, spawn_and_wait, with_local_runner};
    use super::{TestRunSpec, apply_impact_plan_in, quint_test_call, test_runner_kind};
    use crate::runner_impact::{ImpactTestPlan, ImpactedTest};
    use crate::runner_impact::{quint_file_filters, runner_filter_args};
    use std::collections::{BTreeMap, BTreeSet};
    #[cfg(unix)]
    use std::fs;
    #[cfg(unix)]
    use std::path::Path;

    fn spec(command: &str, args: &[&str]) -> TestRunSpec {
        TestRunSpec::new(
            command,
            args.iter().map(ToString::to_string).collect(),
            None,
            None,
        )
    }

    /// A non-fallback plan selecting `(path, runner, name)` tests, with the engine's own filters.
    fn plan(tests: &[(&str, &str, &str)]) -> ImpactTestPlan {
        let mut plan = ImpactTestPlan {
            visited_symbols: 5,
            ..ImpactTestPlan::default()
        };
        let mut by_runner: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for (path, runner, name) in tests {
            plan.tests.push(ImpactedTest {
                symbol_id: format!("sym_{name}"),
                name: (*name).to_string(),
                kind: "run".to_string(),
                language: "quint".to_string(),
                container_id: format!("ctr:{path}"),
                path: (*path).to_string(),
                runner: (*runner).to_string(),
                filters: vec![(*name).to_string()],
                depth: 1,
            });
            by_runner
                .entry((*runner).to_string())
                .or_default()
                .insert((*name).to_string());
        }
        plan.suggested_filters = by_runner
            .iter()
            .map(|(r, n)| (r.clone(), runner_filter_args(r, n)))
            .collect();
        plan.suggested_filters
            .extend(quint_file_filters(&plan.tests));
        plan
    }

    fn quint_plan() -> ImpactTestPlan {
        plan(&[
            ("models/commit.qnt", "quint", "bTest"),
            ("models/commit.qnt", "quint", "aTest"),
            ("models/gc.qnt", "quint", "gcTest"),
            ("src/lib.rs", "cargo", "rust_only"),
        ])
    }

    #[cfg(unix)]
    fn put(root: &Path, rel: &str, text: &str) -> std::io::Result<()> {
        let p = root.join(rel);
        if let Some(dir) = p.parent() {
            fs::create_dir_all(dir)?;
        }
        fs::write(p, text)
    }

    #[test]
    fn quint_test_invocations_are_recognized_and_other_commands_are_not() {
        for (cmd, args) in [
            ("quint", &["test", "models/commit.qnt"][..]),
            (
                "models/node_modules/.bin/quint",
                &["test", "models/commit.qnt"][..],
            ),
            ("npx", &["quint", "test", "models/commit.qnt"][..]),
            (
                "npx",
                &[
                    "-y",
                    "@informalsystems/quint@0.35.0",
                    "test",
                    "models/commit.qnt",
                ][..],
            ),
            (
                "bunx",
                &[
                    "--no-install",
                    "@informalsystems/quint",
                    "test",
                    "--main",
                    "commit",
                    "models/commit.qnt",
                ][..],
            ),
        ] {
            assert_eq!(
                test_runner_kind(&spec(cmd, args)),
                Some("quint"),
                "{cmd} {args:?}"
            );
        }
        for (cmd, args) in [
            ("quint", &["verify", "models/commit.qnt"][..]),
            ("quint", &["run", "models/commit.qnt"][..]),
            ("quint", &[][..]),
            ("npx", &["@other/quint", "test", "x.qnt"][..]),
            ("npx", &["--package", "quint", "quint", "test", "x.qnt"][..]),
            ("npx", &["eslint", "."][..]),
        ] {
            assert_eq!(test_runner_kind(&spec(cmd, args)), None, "{cmd} {args:?}");
        }
        let call = quint_test_call(&spec(
            "npx",
            &[
                "-y",
                "quint",
                "test",
                "--main",
                "commit",
                "./models/commit.qnt",
            ],
        ));
        assert_eq!(
            call.map(|c| (c.test_at, c.file)),
            Some((2, Some("./models/commit.qnt".to_string())))
        );
    }

    #[test]
    fn impacted_only_appends_an_anchored_match_for_the_commands_own_module() {
        let p = quint_plan();
        let (narrowed, run) =
            apply_impact_plan_in(spec("quint", &["test", "models/commit.qnt"]), &p, None);
        assert_eq!(
            narrowed.args,
            ["test", "models/commit.qnt", "--match", "^(aTest|bTest)$"]
        );
        assert_eq!(
            run.tests,
            Some(vec!["aTest".to_string(), "bTest".to_string()])
        );
        let note = run.note.unwrap_or_default();
        assert!(
            note.contains("2 impacted `quint` run(s) of `models/commit.qnt`"),
            "{note}"
        );
        // `npx`, a `./` prefix and options before the module; never another module's runs.
        let (narrowed, run) = apply_impact_plan_in(
            spec(
                "npx",
                &["-y", "quint", "test", "--main", "gc", "./models/gc.qnt"],
            ),
            &p,
            None,
        );
        assert_eq!(
            narrowed.args,
            [
                "-y",
                "quint",
                "test",
                "--main",
                "gc",
                "./models/gc.qnt",
                "--match",
                "^(gcTest)$"
            ]
        );
        assert_eq!(run.tests, Some(vec!["gcTest".to_string()]));
        // Exactly the engine's per-module `quint test <file> --match ..` suggestion.
        assert_eq!(
            p.suggested_filters["quint:models/gc.qnt"][2..],
            narrowed.args[6..]
        );
    }

    #[test]
    fn unprovable_quint_selections_keep_the_full_command() {
        let p = quint_plan();
        let cases: [(&[&str], &str); 4] = [
            (
                &["test", "models/sync.qnt"],
                "no impacted `quint` runs in `models/sync.qnt`",
            ),
            (
                &["test", "models/commit.qnt", "--match", "aTest"],
                "already selects runs with `--match`",
            ),
            (
                &["test", "--match=aTest", "models/commit.qnt"],
                "already selects runs with `--match`",
            ),
            (&["test"], "names no `.qnt` input module"),
        ];
        for (args, why) in cases {
            let (kept, run) = apply_impact_plan_in(spec("quint", args), &p, None);
            assert_eq!(kept.args, args);
            assert!(run.tests.is_none(), "{args:?}");
            let note = run.note.unwrap_or_default();
            assert!(
                note.contains("ran the FULL command") && note.contains(why),
                "{note}"
            );
        }
        let mut fell_back = quint_plan();
        fell_back.fallback_to_full = true;
        fell_back.fallback_reason = Some("touched `models/package.json`".to_string());
        let (kept, run) = apply_impact_plan_in(
            spec("quint", &["test", "models/commit.qnt"]),
            &fell_back,
            None,
        );
        assert_eq!(kept.args, ["test", "models/commit.qnt"]);
        assert!(run.tests.is_none());
        assert!(run.note.unwrap_or_default().contains("fell back"));
    }

    /// A fake installed Quint CLI that echoes its arguments.
    #[cfg(unix)]
    fn fake_quint(root: &Path, rel: &str) -> std::io::Result<()> {
        use std::os::unix::fs::PermissionsExt as _;
        put(root, rel, "#!/bin/sh\necho \"quint $*\"\n")?;
        fs::set_permissions(root.join(rel), fs::Permissions::from_mode(0o755))
    }

    #[cfg(unix)]
    #[test]
    fn the_models_node_modules_quint_runs_through_the_sparse_overlay_symlink() {
        let repo = ScratchDir::create().unwrap();
        let root = repo.path();
        put(root, "models/package.json", "{}\n").unwrap();
        put(root, "models/commit.qnt", "module commit {}\n").unwrap();
        fake_quint(root, "models/node_modules/.bin/quint").unwrap();
        let empty_path = ScratchDir::create().unwrap();
        let no_path = |mut s: TestRunSpec| {
            s.env
                .push(("PATH".to_string(), empty_path.path().display().to_string()));
            s
        };

        // A bare `quint` missing from PATH, and `npx quint`, run the models package's install.
        let bare = with_local_runner(
            no_path(spec("quint", &["test", "models/commit.qnt"])),
            Some(root),
        );
        assert_eq!(bare.command, "models/node_modules/.bin/quint");
        assert_eq!(bare.args, ["test", "models/commit.qnt"]);
        let npx = with_local_runner(
            spec(
                "npx",
                &[
                    "-y",
                    "@informalsystems/quint",
                    "test",
                    "./models/commit.qnt",
                    "--match",
                    "^(aTest)$",
                ],
            ),
            Some(root),
        );
        assert_eq!(npx.command, "models/node_modules/.bin/quint");
        assert_eq!(
            npx.args,
            ["test", "./models/commit.qnt", "--match", "^(aTest)$"]
        );
        // Explicit programs, other subcommands, modules outside any install, escaping paths and
        // runs without a repo_root are left alone.
        for kept in [
            spec(
                "models/node_modules/.bin/quint",
                &["test", "models/commit.qnt"],
            ),
            no_path(spec("quint", &["verify", "models/commit.qnt"])),
            no_path(spec("quint", &["test", "specs/other.qnt"])),
            no_path(spec("quint", &["test", "../outside/x.qnt"])),
            no_path(spec("quint", &["test", "/abs/x.qnt"])),
        ] {
            let out = with_local_runner(kept.clone(), Some(root));
            assert_eq!((out.command, out.args), (kept.command, kept.args));
        }
        let unrooted =
            with_local_runner(no_path(spec("quint", &["test", "models/commit.qnt"])), None);
        assert_eq!(unrooted.command, "quint");

        // In the sandbox `models/node_modules` is ONE symlink into repo_root (never copied), and
        // the rewritten relative program resolves and runs through it.
        let ws = ScratchDir::create().unwrap();
        let mut overlay = Overlay::default();
        let owned: BTreeSet<&str> = ["models/commit.qnt"].into();
        let touched: BTreeSet<String> = [String::new(), "models".to_string()].into();
        overlay
            .walk(root, "", ws.path(), &touched, &owned, &owned)
            .unwrap();
        let link = fs::symlink_metadata(ws.path().join("models/node_modules")).unwrap();
        assert!(link.file_type().is_symlink());
        assert_eq!(overlay.linked_dirs, 1);
        let out = spawn_and_wait(&bare, ws.path(), Some(root)).unwrap();
        assert!(out.success, "{}", out.stderr);
        assert_eq!(out.stdout.trim(), "quint test models/commit.qnt");
    }
}

#[cfg(test)]
mod swift_runner_tests {
    use super::{
        BUILD_OUTPUT_DIRS, PACKAGE_MANIFESTS, TestRunSpec, apply_impact_plan, apply_impact_plan_in,
        child_args, isolated_swift_scratch_dir, test_runner_kind,
    };
    use crate::runner_impact::{ImpactTestPlan, ImpactedTest};
    use std::collections::BTreeSet;
    use std::path::Path;

    fn spec(command: &str, args: &[&str]) -> TestRunSpec {
        TestRunSpec::new(
            command,
            args.iter().map(ToString::to_string).collect(),
            None,
            None,
        )
    }

    /// An impact plan selecting the Swift tests `(path, name)` plus one unrelated `node` test,
    /// with the engine's own `suggested_filters`.
    fn swift_plan(tests: &[(&str, &str)]) -> ImpactTestPlan {
        let mut plan = ImpactTestPlan {
            visited_symbols: 5,
            ..ImpactTestPlan::default()
        };
        let mut push = |path: &str, runner: &str, name: &str| {
            plan.tests.push(ImpactedTest {
                symbol_id: format!("s:{path}:{name}"),
                name: name.to_string(),
                kind: "method".to_string(),
                language: runner.to_string(),
                container_id: format!("c:{path}"),
                path: path.to_string(),
                runner: runner.to_string(),
                filters: vec![name.to_string()],
                depth: 1,
            });
        };
        for (path, name) in tests {
            push(path, "swift", name);
        }
        push("web/a.test.ts", "node", "adds");
        for runner in ["swift", "node"] {
            let names: BTreeSet<String> = plan
                .tests
                .iter()
                .filter(|t| t.runner == runner)
                .map(|t| t.name.clone())
                .collect();
            plan.suggested_filters.insert(
                runner.to_string(),
                crate::runner_impact::runner_filter_args(runner, &names),
            );
        }
        plan
    }

    #[test]
    fn swift_test_is_a_recognized_runner() {
        assert_eq!(test_runner_kind(&spec("swift", &["test"])), Some("swift"));
        assert_eq!(
            test_runner_kind(&spec("/usr/bin/swift", &["test", "--parallel"])),
            Some("swift")
        );
        assert_eq!(test_runner_kind(&spec("swift-test", &[])), Some("swift"));
        assert_eq!(test_runner_kind(&spec("swift", &["build"])), None);
        assert_eq!(test_runner_kind(&spec("swift", &["--version"])), None);
        assert_eq!(test_runner_kind(&spec("swiftc", &["test"])), None);
    }

    #[test]
    fn impacted_only_appends_one_swift_filter_regex() {
        let plan = swift_plan(&[
            ("Tests/CoreTests/ParserTests.swift", "ParserTests.testParse"),
            ("Tests/CoreTests/ParserTests.swift", "parsesEmpty"),
        ]);
        let (s, run) = apply_impact_plan(spec("swift", &["test", "--parallel"]), &plan);
        assert_eq!(
            s.args,
            [
                "test",
                "--parallel",
                "--filter",
                "ParserTests[./]testParse|parsesEmpty"
            ]
        );
        assert_eq!(
            run.tests,
            Some(vec![
                "ParserTests.testParse".to_string(),
                "parsesEmpty".to_string()
            ])
        );
        let note = run.note.unwrap_or_default();
        assert!(
            note.contains("running 2 impacted `swift` test filter(s)"),
            "{note}"
        );
        // `apply_impact_plan_in` routes `swift test` through the same runner filters.
        let (s, _) = apply_impact_plan_in(spec("swift", &["test"]), &plan, None);
        assert_eq!(
            s.args,
            ["test", "--filter", "ParserTests[./]testParse|parsesEmpty"]
        );
    }

    #[test]
    fn swift_runs_in_full_when_it_cannot_narrow_soundly() {
        let plan = swift_plan(&[("Tests/CoreTests/ParserTests.swift", "ParserTests.testParse")]);
        // A caller's own selection: a second `--filter` would OR with it and widen the run.
        for own in [
            &["test", "--filter", "Foo"][..],
            &["test", "--filter=Foo"],
            &["test", "-s", "Core.Foo/testA"],
            &["test", "--specifier", "Core.Foo"],
        ] {
            let (s, run) = apply_impact_plan(spec("swift", own), &plan);
            assert_eq!(s.args, own, "{own:?}");
            assert!(run.tests.is_none());
            let note = run.note.unwrap_or_default();
            assert!(note.contains("already selects tests"), "{note}");
        }
        // Only non-Swift tests impacted.
        let only_node = swift_plan(&[]);
        let (s, run) = apply_impact_plan(spec("swift", &["test"]), &only_node);
        assert_eq!(s.args, ["test"]);
        assert!(
            run.note
                .unwrap_or_default()
                .contains("no impacted `swift` tests")
        );
        // Unsound selection: the full command.
        let mut fell_back = plan.clone();
        fell_back.fallback_to_full = true;
        fell_back.fallback_reason = Some("touched `Package.swift`".to_string());
        let (s, run) = apply_impact_plan(spec("swift", &["test"]), &fell_back);
        assert_eq!(s.args, ["test"]);
        assert!(run.note.unwrap_or_default().contains("Package.swift"));
    }

    #[test]
    fn swiftpm_builds_use_an_isolated_scratch_path_outside_repo_root() {
        let root = Path::new("/work/repo");
        let dir = isolated_swift_scratch_dir(Some(root), "");
        assert!(!dir.starts_with(root), "{}", dir.display());
        assert!(dir.starts_with(std::env::temp_dir()));
        assert_eq!(dir, isolated_swift_scratch_dir(Some(root), ""));
        assert_ne!(dir, isolated_swift_scratch_dir(Some(root), "Packages/Core"));
        assert_ne!(
            dir,
            isolated_swift_scratch_dir(Some(Path::new("/other")), "")
        );
        let scratch = dir.to_string_lossy().into_owned();
        for (command, args, want) in [
            (
                "swift",
                &["test"][..],
                &["test", "--scratch-path", &scratch][..],
            ),
            (
                "swift",
                &["test", "--filter", "X"],
                &["test", "--scratch-path", &scratch, "--filter", "X"],
            ),
            ("swift", &["build"], &["build", "--scratch-path", &scratch]),
            (
                "swift-test",
                &["--parallel"],
                &["--scratch-path", &scratch, "--parallel"],
            ),
        ] {
            assert_eq!(
                child_args(&spec(command, args), Some(root)),
                want,
                "{args:?}"
            );
        }
        let pkg = isolated_swift_scratch_dir(Some(root), "Packages/Core");
        assert_eq!(
            child_args(
                &spec("swift", &["test", "--package-path", "Packages/Core"]),
                Some(root)
            ),
            [
                "test",
                "--scratch-path",
                &pkg.to_string_lossy(),
                "--package-path",
                "Packages/Core"
            ]
        );
        // The caller's own scratch / build path, non-building subcommands and other tools are
        // left as given.
        for (command, args) in [
            ("swift", &["test", "--scratch-path", "/tmp/b"][..]),
            ("swift", &["test", "--build-path=/tmp/b"]),
            ("swift", &["package", "resolve"]),
            ("swift", &["--version"]),
            ("cargo", &["test"]),
            ("sh", &["-c", "swift test"]),
        ] {
            assert_eq!(
                child_args(&spec(command, args), Some(root)),
                args,
                "{args:?}"
            );
        }
    }

    #[test]
    fn swift_packages_and_build_dirs_are_known_to_the_sandbox() {
        assert!(PACKAGE_MANIFESTS.contains(&"Package.swift"));
        assert!(BUILD_OUTPUT_DIRS.contains(&".build"));
        assert!(BUILD_OUTPUT_DIRS.contains(&"DerivedData"));
    }

    /// `.build/` of a touched Swift package (a real dir or a symlink) is never linked into the
    /// sandbox, so `swift test` can never write `repo_root`'s build products.
    #[cfg(unix)]
    #[test]
    fn swiftpm_build_dir_of_a_touched_package_is_left_out_of_the_sandbox() {
        use super::{Overlay, ScratchDir};
        use std::fs;
        let repo = ScratchDir::create().unwrap();
        let root = repo.path();
        for rel in [
            "Pkg/Package.swift",
            "Pkg/Sources/Core/Parser.swift",
            "Pkg/.build/debug/stale.o",
            "Other/.build/debug/other.o",
        ] {
            let p = root.join(rel);
            fs::create_dir_all(p.parent().unwrap()).unwrap();
            fs::write(p, "x\n").unwrap();
        }
        std::os::unix::fs::symlink(root.join("Other/.build"), root.join("Pkg/Sources/.build"))
            .unwrap();
        let ws = ScratchDir::create().unwrap();
        let touched: BTreeSet<String> = ["", "Pkg", "Pkg/Sources", "Pkg/Sources/Core"]
            .iter()
            .map(ToString::to_string)
            .collect();
        let owned: BTreeSet<&str> = ["Pkg/Sources/Core/Parser.swift"].into();
        let mut overlay = Overlay::default();
        overlay
            .walk(root, "", ws.path(), &touched, &owned, &owned)
            .unwrap();
        assert_eq!(overlay.isolated_build_dirs, 2);
        assert!(ws.path().join("Pkg/Package.swift").is_file());
        assert!(fs::symlink_metadata(ws.path().join("Pkg/.build")).is_err());
        assert!(fs::symlink_metadata(ws.path().join("Pkg/Sources/.build")).is_err());
    }
}

/// Mirror package paths with existing build outputs so the sandbox never exposes those
/// outputs through a package symlink. Only packages with no projected or deleted files
/// anywhere beneath them are eligible to reuse the output.
fn prebuilt_package_roots(
    root: &Path,
    sources: &BTreeSet<String>,
    owned: &BTreeSet<&str>,
    touched: &mut BTreeSet<String>,
) -> BTreeSet<String> {
    let mut seen = BTreeSet::new();
    let mut prebuilt = BTreeSet::new();
    for source in sources {
        for dir in Path::new(source).ancestors().skip(1) {
            if !seen.insert(dir) {
                break;
            }
            let package = root.join(dir);
            if !PACKAGE_MANIFESTS.iter().any(|m| package.join(m).is_file())
                || !BUILD_OUTPUT_DIRS.iter().any(|name| {
                    fs::symlink_metadata(package.join(name))
                        .is_ok_and(|meta| meta.is_dir() || meta.file_type().is_symlink())
                })
            {
                continue;
            }
            touched.extend(
                dir.ancestors()
                    .take_while(|dir| !dir.as_os_str().is_empty())
                    .map(|dir| dir.to_string_lossy().replace('\\', "/")),
            );
            if !owned.iter().any(|path| Path::new(path).starts_with(dir)) {
                prebuilt.insert(dir.to_string_lossy().replace('\\', "/"));
            }
        }
    }
    prebuilt
}

/// Materialize a run with `overlay` (its caps, and the [`SlotRecorder`] of a workspace slot)
/// into `ws`: an empty dir, or a warm slot's workspace applied in place. The sparse overlay of `repo_root` (never written
/// to) over the dirs touched by `files` / `deleted` and their packages' mirrored sources, plus
/// `keep_real` (dirs that must stay real directories, see [`materialize_slot`]), then every
/// projected file as a brand-new file.
fn materialize(
    repo_root: Option<&Path>,
    plan: &Materialization,
    files: &BTreeMap<String, String>,
    deleted: &BTreeSet<&str>,
    ws: &Path,
    keep_real: &BTreeSet<String>,
    mut overlay: Overlay,
) -> Result<Overlay, String> {
    if let Some(root) = repo_root {
        // Package roots of every projected / deleted file: their source dirs are mirrored so a
        // realpath-resolving module loader never escapes into repo_root.
        let roots: BTreeSet<String> = files
            .keys()
            .map(String::as_str)
            .chain(deleted.iter().copied())
            .map(|rel| package_root(root, rel))
            .collect();
        let mirrored: BTreeSet<&str> = plan
            .source_paths
            .iter()
            .map(String::as_str)
            .filter(|p| {
                roots.iter().any(|r| {
                    r.is_empty()
                        || p.strip_prefix(r.as_str())
                            .is_some_and(|t| t.starts_with('/'))
                })
            })
            .collect();
        let mut touched: BTreeSet<String> = keep_real.clone();
        touched.insert(String::new());
        for rel in files
            .keys()
            .map(String::as_str)
            .chain(deleted.iter().copied())
            .chain(mirrored.iter().copied())
        {
            let mut acc = String::new();
            for seg in rel
                .split('/')
                .collect::<Vec<_>>()
                .iter()
                .rev()
                .skip(1)
                .rev()
            {
                if !acc.is_empty() {
                    acc.push('/');
                }
                acc.push_str(seg);
                touched.insert(acc.clone());
            }
        }
        let owned: BTreeSet<&str> = files
            .keys()
            .map(String::as_str)
            .chain(deleted.iter().copied())
            .collect();
        if plan.delta {
            overlay.prebuilt_packages =
                prebuilt_package_roots(root, &plan.source_paths, &owned, &mut touched);
        }
        let tracked_inputs = tracked_build_inputs(root);
        for input in &tracked_inputs {
            overlay.tracked_build_dirs.insert(input.output_dir.clone());
            touched.extend(
                input
                    .output_dir
                    .match_indices('/')
                    .map(|(end, _)| input.output_dir[..end].to_owned()),
            );
        }
        overlay.walk(root, "", ws, &touched, &owned, &mirrored)?;
        copy_tracked_build_inputs(root, ws, &tracked_inputs, &owned, &mut overlay)?;
        overlay.copy_prebuilt_dirs()?;
    }
    for (rel, text) in files {
        overlay.write_projected(ws, rel, text)?;
    }
    overlay.sweep_warm_slot(ws)?;
    Ok(overlay)
}

/// A Cargo test slot's stable workspace, delta-synced for one run ([`materialize_slot`]).
struct SlotWorkspace {
    overlay: Overlay,
    /// The canonical workspace path the command runs in.
    workspace: PathBuf,
    sync: SlotSync,
}

/// Materialize a run into the STABLE workspace `slot` (issue #93), so every absolute path a build
/// sees (the workspace itself, its path dependencies) is identical across runs and Cargo keeps
/// its incremental fingerprints.
///
/// **Cold** (no recorded `warm` manifest): the run is staged exactly like an ephemeral one
/// ([`materialize`]) in a sibling dir of `slot` (same filesystem), then delta-synced into it
/// ([`SlotSync::sync_dir`]):
///
/// - a file byte-identical to the slot's copy is left alone (same inode, same mtime);
/// - a new or changed file becomes a NEW inode with a fresh mtime ([`place_fresh`]), so Cargo
///   always rebuilds what changed, even when its `repo_root` source is older than the last build;
/// - everything else in the slot (files of earlier runs, whatever the last command created) is
///   removed, never following links;
/// - a directory that is already real in the slot stays real (it is mirrored again instead of
///   becoming one symlink into `repo_root`), so reverting a file there to its `repo_root` version
///   is a rewrite with a fresh mtime, never an old-mtime file behind a symlink.
///
/// **Warm** (`warm` holds the manifest of the slot's last successful run, issue #216): the run is
/// applied IN PLACE ([`SlotRecorder`]) with the same outcome, but without staging a second copy
/// of the overlay or reading any file's bytes. An entry whose source is unchanged (a `repo_root`
/// file's stamp, a projected file's hash, a link's target) AND that is still exactly as the last
/// run left it (its stamp, its link target) is kept as it is: no copy, no `mklink /J`. Whatever
/// the last command changed, created or deleted is restored fresh or removed, and every dir the
/// last run mirrored stays real. The manifest is taken before the slot is touched and recorded
/// again only once the run is fully applied, so a run that fails part-way leaves the next cold.
///
/// `repo_root` is never written: replaced entries are unlinked first, never written through. The
/// caller must hold `slot` (and `warm`) exclusively for the whole run.
fn materialize_slot(
    slot: &Path,
    repo_root: Option<&Path>,
    plan: &Materialization,
    files: &BTreeMap<String, String>,
    deleted: &BTreeSet<&str>,
    caps: ScaffoldCaps,
    warm: Option<&WarmSlot>,
) -> Result<SlotWorkspace, String> {
    if !target_dir_outside_repo(slot, repo_root) {
        return Err(format!(
            "workspace slot {} must be absolute and outside repo_root",
            slot.display()
        ));
    }
    fs::create_dir_all(slot).map_err(|e| format!("mkdir {}: {e}", slot.display()))?;
    let workspace = fs::canonicalize(slot)
        .map(plain_path)
        .map_err(|e| format!("canonicalize {}: {e}", slot.display()))?;
    let (Some(parent), Some(name)) = (workspace.parent(), workspace.file_name()) else {
        return Err(format!(
            "workspace slot {} has no parent dir",
            workspace.display()
        ));
    };
    if let Some(prev) = warm.and_then(WarmSlot::take) {
        let keep_real: BTreeSet<String> = prev
            .entries
            .iter()
            .filter(|(rel, entry)| entry.want == SlotWant::Dir(true) && !rel.as_os_str().is_empty())
            .map(|(rel, _)| rel.to_string_lossy().replace('\\', "/"))
            .collect();
        let recorder = SlotRecorder {
            ws: workspace.clone(),
            prev: Some(prev.entries),
            racy_from: prev.racy_from,
            ..SlotRecorder::default()
        };
        let overlay = Overlay {
            caps,
            slot: Some(recorder),
            ..Overlay::default()
        };
        let mut overlay = materialize(
            repo_root, plan, files, deleted, &workspace, &keep_real, overlay,
        )?;
        let recorder = overlay.slot.take().unwrap_or_default();
        if let Some(handle) = warm {
            handle.store(SlotManifest {
                entries: recorder.next,
                racy_from: applied_at(parent, name),
            });
        }
        let sync = SlotSync {
            state: "warm",
            reused_files: overlay.reused_files,
            reused_bytes: overlay.reused_bytes,
            reused_links: overlay.reused_links,
            ..recorder.sync
        };
        return Ok(SlotWorkspace {
            overlay,
            workspace,
            sync,
        });
    }
    let staging = ScratchDir::create_in(parent, &format!(".{}.staging", name.to_string_lossy()))?;
    let mut keep_real = BTreeSet::new();
    slot_real_dirs(&workspace, "", &mut keep_real);
    let overlay = Overlay {
        caps,
        slot: warm.map(|_| SlotRecorder {
            ws: staging.path().to_path_buf(),
            ..SlotRecorder::default()
        }),
        ..Overlay::default()
    };
    let mut overlay = materialize(
        repo_root,
        plan,
        files,
        deleted,
        staging.path(),
        &keep_real,
        overlay,
    )?;
    let mut sync = SlotSync {
        state: "cold",
        ..SlotSync::default()
    };
    sync.sync_dir(staging.path(), &workspace)?;
    drop(staging);
    if let (Some(handle), Some(recorder)) = (warm, overlay.slot.take()) {
        // Stamp what the sync left in the slot: the next run on it is warm.
        let manifest = recorder
            .next
            .into_iter()
            .map(|(rel, mut entry)| {
                entry.placed = placed_state(&workspace.join(&rel));
                (rel, entry)
            })
            .collect();
        handle.store(SlotManifest {
            entries: manifest,
            racy_from: applied_at(parent, name),
        });
    }
    Ok(SlotWorkspace {
        overlay,
        workspace,
        sync,
    })
}

/// Collect (relative to `root`) every REAL directory under `root/rel`, never descending through a
/// link; [`SKIP_DIRS`] and [`BUILD_OUTPUT_DIRS`] are left out (they are never mirrored from
/// `repo_root`).
fn slot_real_dirs(root: &Path, rel: &str, out: &mut BTreeSet<String>) {
    let Ok(entries) = fs::read_dir(root.join(rel)) else {
        return;
    };
    for ent in entries.flatten() {
        let name = ent.file_name().to_string_lossy().to_string();
        if SKIP_DIRS.contains(&name.as_str()) || BUILD_OUTPUT_DIRS.contains(&name.as_str()) {
            continue;
        }
        if fs::symlink_metadata(ent.path()).is_ok_and(|meta| meta.is_dir()) {
            let child = if rel.is_empty() {
                name
            } else {
                format!("{rel}/{name}")
            };
            slot_real_dirs(root, &child, out);
            out.insert(child);
        }
    }
}

/// What delta-syncing a staged run into a stable test-slot workspace did
/// ([`materialize_slot`]).
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize)]
pub struct SlotSync {
    /// Files byte-identical to the slot's copy, left untouched (same inode, same mtime).
    pub unchanged_files: usize,
    /// New or changed files placed as fresh inodes (mtime: now).
    pub written_files: usize,
    /// Symlinks (re)created because they were new or pointed elsewhere.
    pub relinked: usize,
    /// Stale entries removed: left by an earlier run, or created by its command.
    pub removed_entries: usize,
    /// `warm` when only this run's delta was applied IN PLACE over the slot's last successful
    /// run (issue #216), keeping every untouched file and link the slot still held unchanged;
    /// `cold` when the whole overlay was staged and synced into the slot.
    pub state: &'static str,
    /// Untouched `repo_root` files of touched dirs a warm slot already held unchanged: kept,
    /// NOT copied (not in the report's `copied_files` / `cloned_files`).
    pub reused_files: usize,
    pub reused_bytes: u64,
    /// Untouched directories (and `repo_root` symlinks) a warm slot already held as links:
    /// kept, NOT relinked (not in the report's `linked_dirs`; on Windows, no `mklink /J`).
    pub reused_links: usize,
}

impl SlotSync {
    /// Make the real directory `to` hold exactly what the staged directory `from` holds, never
    /// following a link on either side: stale entries of `to` are removed, byte-identical files
    /// are kept as they are (inode and mtime), every other file is placed as a fresh inode
    /// ([`place_fresh`]), links are recreated verbatim and real subdirectories recurse. Entries
    /// moved out of `from` are gone from it afterwards.
    fn sync_dir(&mut self, from: &Path, to: &Path) -> Result<(), String> {
        let mut wanted: BTreeMap<std::ffi::OsString, fs::Metadata> = BTreeMap::new();
        for ent in fs::read_dir(from).map_err(|e| format!("readdir {}: {e}", from.display()))? {
            let ent = ent.map_err(|e| format!("readdir {}: {e}", from.display()))?;
            let path = ent.path();
            let meta =
                fs::symlink_metadata(&path).map_err(|e| format!("stat {}: {e}", path.display()))?;
            wanted.insert(ent.file_name(), meta);
        }
        for ent in fs::read_dir(to).map_err(|e| format!("readdir {}: {e}", to.display()))? {
            let ent = ent.map_err(|e| format!("readdir {}: {e}", to.display()))?;
            if !wanted.contains_key(&ent.file_name()) {
                remove_entry(&ent.path())?;
                self.removed_entries += 1;
            }
        }
        for (name, meta) in &wanted {
            let (src, dst) = (from.join(name), to.join(name));
            let have = fs::symlink_metadata(&dst).ok();
            if meta.is_dir() {
                if !have.as_ref().is_some_and(fs::Metadata::is_dir) {
                    if have.is_some() {
                        remove_entry(&dst)?;
                        self.removed_entries += 1;
                    }
                    fs::create_dir(&dst).map_err(|e| format!("mkdir {}: {e}", dst.display()))?;
                }
                self.sync_dir(&src, &dst)?;
            } else if meta.file_type().is_symlink() {
                let target =
                    fs::read_link(&src).map_err(|e| format!("readlink {}: {e}", src.display()))?;
                let same = have.as_ref().is_some_and(|h| h.file_type().is_symlink())
                    && fs::read_link(&dst).is_ok_and(|t| t == target);
                if !same {
                    if have.is_some() {
                        remove_entry(&dst)?;
                    }
                    fs::rename(&src, &dst).map_err(|e| format!("rename {}: {e}", dst.display()))?;
                    self.relinked += 1;
                }
            } else if meta.is_file() {
                let unchanged = have.as_ref().is_some_and(|h| {
                    #[cfg(unix)]
                    {
                        use std::os::unix::fs::PermissionsExt as _;
                        if ((h.permissions().mode() ^ meta.permissions().mode()) & 0o111) != 0 {
                            return false;
                        }
                    }
                    h.is_file() && same_file_bytes(&src, meta, &dst, h)
                });
                if unchanged {
                    self.unchanged_files += 1;
                } else {
                    if have.is_some() {
                        remove_entry(&dst)?;
                    }
                    place_fresh(&src, &dst, meta)?;
                    self.written_files += 1;
                }
            }
        }
        Ok(())
    }
}

/// Place the staged file `src` (`meta`) at the free path `dst` as a NEW inode whose mtime is now
/// (a plain byte copy, never a clone, which could carry `repo_root`'s older mtime), so Cargo
/// re-fingerprints it. A file above [`COPY_MAX_BYTES`] (possibly hard-linked to `repo_root`, see
/// [`Overlay::place_file`]) is moved as it is instead and never written.
fn place_fresh(src: &Path, dst: &Path, meta: &fs::Metadata) -> Result<(), String> {
    if meta.len() > COPY_MAX_BYTES {
        return fs::rename(src, dst).map_err(|e| format!("rename {}: {e}", dst.display()));
    }
    copy_fresh(src, dst, meta)
}

/// Remove `path` WITHOUT following links: a real directory with its whole tree, anything else
/// (a file, a symlink, a junction) as the entry itself.
fn remove_entry(path: &Path) -> Result<(), String> {
    let meta = fs::symlink_metadata(path).map_err(|e| format!("stat {}: {e}", path.display()))?;
    let removed = if meta.is_dir() {
        fs::remove_dir_all(path)
    } else {
        fs::remove_file(path).or_else(|_| fs::remove_dir(path))
    };
    removed.map_err(|e| format!("remove {}: {e}", path.display()))
}

/// Whether the regular files `left` (`left_meta`) and `right` (`right_meta`) hold the same bytes
/// with the same permissions (the same inode trivially does). Any read error counts as a
/// difference, so the caller rewrites the file.
fn same_file_bytes(
    left: &Path,
    left_meta: &fs::Metadata,
    right: &Path,
    right_meta: &fs::Metadata,
) -> bool {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt as _;
        if (left_meta.dev(), left_meta.ino()) == (right_meta.dev(), right_meta.ino()) {
            return true;
        }
    }
    if left_meta.len() != right_meta.len() || left_meta.permissions() != right_meta.permissions() {
        return false;
    }
    let (Ok(mut left_file), Ok(mut right_file)) = (fs::File::open(left), fs::File::open(right))
    else {
        return false;
    };
    let mut left_buf = vec![0_u8; 64 * 1024];
    let mut right_buf = vec![0_u8; 64 * 1024];
    loop {
        let (Ok(left_len), Ok(right_len)) = (
            read_full(&mut left_file, &mut left_buf),
            read_full(&mut right_file, &mut right_buf),
        ) else {
            return false;
        };
        if left_len != right_len || left_buf.get(..left_len) != right_buf.get(..right_len) {
            return false;
        }
        if left_len == 0 {
            return true;
        }
    }
}

/// Fill `buf` from `file` as far as it goes; returns the bytes read (`< buf.len()` only at EOF).
fn read_full(file: &mut fs::File, buf: &mut [u8]) -> std::io::Result<usize> {
    let mut filled = 0;
    while let Some(rest) = buf.get_mut(filled..) {
        if rest.is_empty() {
            break;
        }
        match file.read(rest)? {
            0 => break,
            n => filled += n,
        }
    }
    Ok(filled)
}

#[cfg(all(test, unix))]
mod workspace_slot_tests {
    use super::{Materialization, ScaffoldCaps, ScratchDir, SlotSync, materialize_slot};
    use sace_model::Snapshot;
    use std::collections::{BTreeMap, BTreeSet};
    use std::fs;
    use std::io;
    use std::os::unix::fs::MetadataExt as _;
    use std::path::Path;
    use std::time::{Duration, SystemTime};

    fn put(root: &Path, rel: &str, text: &str) -> io::Result<()> {
        let path = root.join(rel);
        if let Some(dir) = path.parent() {
            fs::create_dir_all(dir)?;
        }
        fs::write(path, text)
    }

    fn mtime(path: &Path) -> io::Result<SystemTime> {
        fs::symlink_metadata(path)?.modified()
    }

    fn ino(path: &Path) -> io::Result<u64> {
        Ok(fs::symlink_metadata(path)?.ino())
    }

    /// A long-ago mtime, older than any build.
    fn ancient() -> SystemTime {
        SystemTime::UNIX_EPOCH + Duration::from_secs(1_000_000)
    }

    fn set_mtime(path: &Path, at: SystemTime) -> io::Result<()> {
        fs::File::options().write(true).open(path)?.set_modified(at)
    }

    fn plan(sources: &[&str]) -> Materialization {
        let mut plan = Materialization::full(Snapshot::default(), &BTreeSet::new());
        plan.source_paths = sources.iter().map(ToString::to_string).collect();
        plan
    }

    fn one_file(rel: &str, text: &str) -> BTreeMap<String, String> {
        [(rel.to_string(), text.to_string())].into()
    }

    #[test]
    fn unchanged_files_keep_inode_and_mtime_while_changed_ones_get_a_fresh_one() {
        let slot = ScratchDir::create().unwrap();
        let first = ScratchDir::create().unwrap();
        put(first.path(), "Cargo.toml", "[package]\n").unwrap();
        put(first.path(), "src/a.rs", "pub fn a() {}\n").unwrap();
        put(first.path(), "src/b.rs", "pub fn b() {}\n").unwrap();
        let mut sync = SlotSync::default();
        sync.sync_dir(first.path(), slot.path()).unwrap();
        assert_eq!(sync.written_files, 3);
        let (a, b) = (slot.path().join("src/a.rs"), slot.path().join("src/b.rs"));
        // The last build ran long after these files were written.
        set_mtime(&a, ancient()).unwrap();
        set_mtime(&b, ancient()).unwrap();
        let a_ino = ino(&a).unwrap();
        // The last command left junk behind, and a link to a directory outside the slot.
        put(slot.path(), "src/junk.txt", "junk").unwrap();
        put(slot.path(), "tmp/out/x.bin", "x").unwrap();
        let outside = ScratchDir::create().unwrap();
        put(outside.path(), "keep.txt", "keep").unwrap();
        std::os::unix::fs::symlink(outside.path(), slot.path().join("ext")).unwrap();

        let second = ScratchDir::create().unwrap();
        put(second.path(), "Cargo.toml", "[package]\n").unwrap();
        put(second.path(), "src/a.rs", "pub fn a() {}\n").unwrap();
        put(second.path(), "src/b.rs", "pub fn b() { /* edited */ }\n").unwrap();
        // A changed file whose staged copy is OLDER than the last build (a `repo_root` clone).
        set_mtime(
            &second.path().join("src/b.rs"),
            SystemTime::UNIX_EPOCH + Duration::from_secs(1_000),
        )
        .unwrap();
        let mut sync = SlotSync::default();
        sync.sync_dir(second.path(), slot.path()).unwrap();
        assert_eq!(
            sync,
            SlotSync {
                unchanged_files: 2,
                written_files: 1,
                relinked: 0,
                removed_entries: 3,
                ..SlotSync::default()
            }
        );
        assert_eq!(
            (ino(&a).unwrap(), mtime(&a).unwrap()),
            (a_ino, ancient()),
            "a.rs was rewritten"
        );
        // (Its inode NUMBER may be reused by the filesystem: the old file was unlinked first.)
        assert!(
            mtime(&b).unwrap() > ancient(),
            "changed b.rs kept an old mtime"
        );
        assert_eq!(
            fs::read_to_string(&b).unwrap(),
            "pub fn b() { /* edited */ }\n"
        );
        for gone in ["src/junk.txt", "tmp", "ext"] {
            assert!(
                fs::symlink_metadata(slot.path().join(gone)).is_err(),
                "{gone} survived the sync"
            );
        }
        assert_eq!(
            fs::read_to_string(outside.path().join("keep.txt")).unwrap(),
            "keep",
            "removing a link followed it"
        );
    }

    #[test]
    fn slot_runs_keep_paths_stable_never_demote_real_dirs_and_never_touch_repo_root() {
        let repo = ScratchDir::create().unwrap();
        let root = repo.path();
        put(root, "Cargo.toml", "[workspace]\n").unwrap();
        put(root, "crates/a/Cargo.toml", "[package]\n").unwrap();
        put(root, "crates/a/src/lib.rs", "pub fn a() {}\n").unwrap();
        put(root, "crates/b/Cargo.toml", "[package]\n").unwrap();
        put(root, "crates/b/src/lib.rs", "pub fn b() {}\n").unwrap();
        let root_b = root.join("crates/b/src/lib.rs");
        set_mtime(&root_b, ancient()).unwrap();
        let sources = ["crates/a/src/lib.rs", "crates/b/src/lib.rs"];
        let slots = ScratchDir::create().unwrap();
        let slot = slots.path().join("workspace-slot-0");
        let caps = ScaffoldCaps::default();
        let none = BTreeSet::new();

        // Run 1 projects an edit of crates/b (an open tx): crates/b is mirrored for real.
        let edit = one_file("crates/b/src/lib.rs", "pub fn b() { 1 }\n");
        let one =
            materialize_slot(&slot, Some(root), &plan(&sources), &edit, &none, caps, None).unwrap();
        let ws = one.workspace.clone();
        let a_dir = fs::symlink_metadata(ws.join("crates/a")).unwrap();
        assert!(
            a_dir.file_type().is_symlink(),
            "untouched crates/a is not a link"
        );
        assert!(fs::symlink_metadata(ws.join("crates/b")).unwrap().is_dir());
        let edited = ws.join("crates/b/src/lib.rs");
        let built_at = ancient() + Duration::from_mins(1);
        set_mtime(&edited, built_at).unwrap();

        // Run 2 (another snapshot) touches only crates/a: crates/b stays a real dir, and its
        // file reverted to repo_root's OLDER version still looks newer than the last build.
        let same = one_file("crates/a/src/lib.rs", "pub fn a() {}\n");
        let two =
            materialize_slot(&slot, Some(root), &plan(&sources), &same, &none, caps, None).unwrap();
        assert_eq!(two.workspace, ws, "the workspace path changed between runs");
        assert!(
            fs::symlink_metadata(ws.join("crates/b")).unwrap().is_dir(),
            "crates/b was demoted to a link into repo_root"
        );
        assert_eq!(fs::read_to_string(&edited).unwrap(), "pub fn b() {}\n");
        assert!(
            mtime(&edited).unwrap() > built_at,
            "reverted file kept an old mtime"
        );
        assert!(fs::symlink_metadata(ws.join("crates/a")).unwrap().is_dir());
        assert_eq!(
            fs::read_to_string(ws.join("crates/a/src/lib.rs")).unwrap(),
            "pub fn a() {}\n"
        );
        assert!(two.sync.unchanged_files >= 1, "{:?}", two.sync);

        // repo_root is never written, and no staging dir is left next to the slot.
        assert_eq!(fs::read_to_string(&root_b).unwrap(), "pub fn b() {}\n");
        assert_eq!(mtime(&root_b).unwrap(), ancient());
        let left: Vec<_> = fs::read_dir(slots.path())
            .unwrap()
            .flatten()
            .map(|ent| ent.file_name())
            .collect();
        assert_eq!(left, vec![std::ffi::OsString::from("workspace-slot-0")]);
    }

    #[test]
    fn a_slot_inside_repo_root_is_refused() {
        let repo = ScratchDir::create().unwrap();
        let inside = repo.path().join("ws");
        let refused = materialize_slot(
            &inside,
            Some(repo.path()),
            &plan(&[]),
            &BTreeMap::new(),
            &BTreeSet::new(),
            ScaffoldCaps::default(),
            None,
        );
        let Err(err) = refused else {
            panic!("a slot inside repo_root was accepted");
        };
        assert!(err.contains("outside repo_root"), "{err}");
        assert!(!inside.exists(), "the refused slot was created");
    }
}

impl RunTestsCall {
    /// Set `key=value` in the command's environment unless this run already sets `key`
    /// (server-side resource caps such as a JVM heap limit, issue #101).
    #[must_use]
    pub fn with_default_env(mut self, key: &str, value: &str) -> Self {
        if let Ok(run) = &mut self.run
            && !run.spec.env.iter().any(|(set, _)| set == key)
        {
            run.spec.env.push((key.to_string(), value.to_string()));
        }
        self
    }
}

/// Copy `src` (`meta`) to the free path `dst` as a NEW inode whose mtime is now (a plain byte
/// copy, never a clone, which could carry the source's older mtime) with `src`'s permissions, so
/// Cargo re-fingerprints it.
fn copy_fresh(src: &Path, dst: &Path, meta: &fs::Metadata) -> Result<(), String> {
    let mut from = fs::File::open(src).map_err(|e| format!("read {}: {e}", src.display()))?;
    let mut to = fs::File::create_new(dst).map_err(|e| format!("write {}: {e}", dst.display()))?;
    std::io::copy(&mut from, &mut to).map_err(|e| format!("write {}: {e}", dst.display()))?;
    drop(to);
    fs::set_permissions(dst, meta.permissions())
        .map_err(|e| format!("chmod {}: {e}", dst.display()))
}

/// What `symlink_metadata` says about a file, enough to tell that it was rewritten, replaced or
/// truncated since it was recorded: length and mtime everywhere, plus inode and ctime on unix
/// (which no unprivileged process can set back). A same-length rewrite within one timestamp tick
/// of the stamp keeps every field equal: [`SlotManifest::racy_from`] re-checks such entries.
#[derive(Debug, Clone, PartialEq, Eq)]
struct FileStamp {
    len: u64,
    modified: Option<std::time::SystemTime>,
    inode: u64,
    changed: (i64, i64),
}

impl FileStamp {
    fn of(meta: &fs::Metadata) -> Self {
        #[cfg(unix)]
        let (inode, changed) = {
            use std::os::unix::fs::MetadataExt as _;
            (meta.ino(), (meta.ctime(), meta.ctime_nsec()))
        };
        #[cfg(not(unix))]
        let (inode, changed) = (0, (0, 0));
        Self {
            len: meta.len(),
            modified: meta.modified().ok(),
            inode,
            changed,
        }
    }
}

/// What a workspace-slot entry is on disk, never following links.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Placed {
    Dir,
    /// A link (a symlink, or an NTFS junction) and its target as read back.
    Link(PathBuf),
    File(FileStamp),
    /// Anything that cannot be read back (an unreadable link, a socket): never reused.
    Unknown,
}

/// The [`Placed`] state of `path` (`None`: nothing is there).
fn placed_state(path: &Path) -> Option<Placed> {
    let meta = fs::symlink_metadata(path).ok()?;
    Some(if meta.file_type().is_symlink() {
        fs::read_link(path).map_or(Placed::Unknown, Placed::Link)
    } else if meta.is_dir() {
        Placed::Dir
    } else if meta.is_file() {
        Placed::File(FileStamp::of(&meta))
    } else {
        Placed::Unknown
    })
}

/// What the overlay placed at a workspace-slot path, and from what. An entry of the previous run
/// is reused only when this run wants exactly the same thing AND the entry is still as placed.
#[derive(Debug, Clone, PartialEq, Eq)]
enum SlotWant {
    /// A real directory; `true`: mirrored from `repo_root` by the walk (it stays real next run).
    Dir(bool),
    /// ONE link to the untouched `repo_root` directory at this source path.
    DirLink(PathBuf),
    /// A `repo_root` symlink, recreated with this verbatim target.
    Link(PathBuf),
    /// An untouched `repo_root` file with this source stamp; `true`: hard-linked to it.
    Scaffold(FileStamp, bool),
    /// A projected file with this sha256 of its text.
    Projected(String),
    /// A Git build input identified by blob object ID and executable mode.
    BuildInput(String, bool),
    /// A small prebuilt output tree copied whole: re-copied every run, never swept into.
    Prebuilt,
}

/// One entry of a warm slot's manifest ([`WarmSlot`]): what was wanted there and how it was left
/// once placed (`None`: nothing, e.g. a link to a dangling target that was skipped).
#[derive(Debug, Clone, PartialEq, Eq)]
struct SlotEntry {
    want: SlotWant,
    placed: Option<Placed>,
}

/// Warm state of ONE stable workspace slot (issue #216): the manifest of what the slot's last
/// successful materialization placed (keyed by path relative to the workspace), so the next run
/// on the slot applies only its delta IN PLACE ([`materialize_slot`]) instead of re-staging the
/// whole overlay and byte-comparing it. A cheap shared handle: the slot's owner keeps one per
/// workspace directory and, like the directory itself, hands it to one run at a time.
#[derive(Debug, Clone, Default)]
pub struct WarmSlot(std::sync::Arc<std::sync::Mutex<Option<SlotManifest>>>);

impl WarmSlot {
    /// Whether the next run on this slot applies only its delta (a manifest is recorded).
    pub fn is_warm(&self) -> bool {
        self.manifest().is_some()
    }

    fn manifest(&self) -> std::sync::MutexGuard<'_, Option<SlotManifest>> {
        // The manifest is only ever replaced whole: a panicked holder leaves a consistent one.
        self.0
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
    }

    /// Take the manifest out (`None`: no successful run yet, or the last one failed part-way).
    fn take(&self) -> Option<SlotManifest> {
        self.manifest().take()
    }

    fn store(&self, manifest: SlotManifest) {
        *self.manifest() = Some(manifest);
    }
}

/// What an [`Overlay`] places into a workspace slot ([`WarmSlot`]). With the previous run's
/// manifest (`prev`, a WARM run) it applies the run IN PLACE: an entry is kept when this run wants
/// exactly what was placed there and it is still as placed; anything else at its path is removed
/// (never followed) and placed fresh; and [`SlotRecorder::sweep`] then removes every entry this
/// run did not place. Without one (a cold run into a fresh staging dir) it only records.
#[derive(Debug, Default)]
struct SlotRecorder {
    /// The directory the overlay is written into.
    ws: PathBuf,
    prev: Option<BTreeMap<PathBuf, SlotEntry>>,
    /// `prev`'s [`SlotManifest::racy_from`].
    racy_from: Option<std::time::SystemTime>,
    /// This run's manifest, keyed by path relative to `ws`.
    next: BTreeMap<PathBuf, SlotEntry>,
    /// What applying the run in place did (warm runs only).
    sync: SlotSync,
}

impl SlotRecorder {
    fn rel(&self, path: &Path) -> PathBuf {
        path.strip_prefix(&self.ws).unwrap_or(path).to_path_buf()
    }

    fn warm(&self) -> bool {
        self.prev.is_some()
    }

    /// Warm runs: `true` when the previous run placed exactly `want` at `dst` and it is still as
    /// placed (it joins this run's manifest as it is); otherwise whatever is at `dst` is removed,
    /// never followed, so the caller places it fresh. A file stamped no earlier than the last
    /// apply finished is racy (a same-length rewrite in that tick leaves its stamp equal): it is
    /// reused only when `same_bytes` confirms its content. Cold runs: always `false`.
    fn reuse(
        &mut self,
        dst: &Path,
        want: &SlotWant,
        same_bytes: impl FnOnce() -> bool,
    ) -> Result<bool, String> {
        let rel = self.rel(dst);
        let racy_from = self.racy_from;
        let Some(prev) = self.prev.as_mut() else {
            return Ok(false);
        };
        let now = placed_state(dst);
        if let Some(entry) = prev.remove(&rel)
            && entry.want == *want
            && entry.placed == now
            && now != Some(Placed::Unknown)
            && !matches!(&entry.placed, Some(Placed::File(stamp)) if racy_from
                .is_none_or(|from| stamp.modified.is_none_or(|at| at >= from)) && !same_bytes())
        {
            if matches!(
                want,
                SlotWant::Scaffold(..) | SlotWant::Projected(_) | SlotWant::BuildInput(..)
            ) {
                self.sync.unchanged_files += 1;
            }
            self.next.insert(rel, entry);
            return Ok(true);
        }
        if now.is_some() {
            remove_entry(dst)?;
        }
        Ok(false)
    }

    /// Record that `want` was just placed at `dst`: stamped now on a warm run, after the sync
    /// into the slot on a cold one.
    fn placed(&mut self, dst: &Path, want: SlotWant) {
        let rel = self.rel(dst);
        let placed = if self.warm() {
            match want {
                SlotWant::Link(_) | SlotWant::DirLink(_) => self.sync.relinked += 1,
                SlotWant::Scaffold(..) | SlotWant::Projected(_) | SlotWant::BuildInput(..) => {
                    self.sync.written_files += 1;
                }
                SlotWant::Dir(_) | SlotWant::Prebuilt => {}
            }
            placed_state(dst)
        } else {
            None
        };
        self.next.insert(rel, SlotEntry { want, placed });
    }

    /// Warm runs: remove, never following links, every entry under `dir` this run did not place:
    /// whatever the previous command created, and whatever this run no longer wants (files of
    /// deleted containers, dirs that became links, stale build outputs).
    fn sweep(&mut self, dir: &Path) -> Result<(), String> {
        let entries = fs::read_dir(dir)
            .map_err(|e| format!("readdir {}: {e}", dir.display()))?
            .collect::<Result<Vec<_>, _>>()
            .map_err(|e| format!("readdir {}: {e}", dir.display()))?;
        for ent in entries {
            let path = ent.path();
            let placed_dir = self
                .next
                .get(&self.rel(&path))
                .map(|entry| matches!(entry.want, SlotWant::Dir(_)));
            match placed_dir {
                Some(true) => {
                    if ent.file_type().is_ok_and(|kind| kind.is_dir()) {
                        self.sweep(&path)?;
                    }
                }
                Some(false) => {}
                None => {
                    remove_entry(&path)?;
                    self.sync.removed_entries += 1;
                }
            }
        }
        Ok(())
    }
}

/// [`Overlay`] seen through its workspace-slot placement methods (issue #216).
type SlotPlacement = Overlay;

/// Workspace-slot placement ([`SlotRecorder`]): every entry the overlay places goes through these,
/// so a warm slot keeps what it already holds and an ephemeral workspace is built as before.
impl SlotPlacement {
    fn warm(&self) -> bool {
        self.slot.as_ref().is_some_and(SlotRecorder::warm)
    }

    /// [`SlotRecorder::reuse`]; `same_bytes` confirms a racy entry's content.
    fn reuse_slot_entry(
        &mut self,
        dst: &Path,
        want: &SlotWant,
        same_bytes: impl FnOnce() -> bool,
    ) -> Result<bool, String> {
        match self.slot.as_mut() {
            Some(slot) => slot.reuse(dst, want, same_bytes),
            None => Ok(false),
        }
    }

    fn record_slot_entry(&mut self, dst: &Path, want: SlotWant) {
        if let Some(slot) = self.slot.as_mut() {
            slot.placed(dst, want);
        }
    }

    /// Make `dst` a REAL directory (`mirrored`: one the walk mirrors from `repo_root`). A warm
    /// slot keeps a real directory already there and removes anything else first, never
    /// following it (a link a test left there must not redirect writes into `repo_root`); a
    /// fresh workspace creates it with its parents.
    fn real_dir(&mut self, dst: &Path, mirrored: bool) -> Result<(), String> {
        if self.warm() {
            let found = fs::symlink_metadata(dst);
            if !found.as_ref().is_ok_and(fs::Metadata::is_dir) {
                if found.is_ok() {
                    remove_entry(dst)?;
                }
                fs::create_dir(dst).map_err(|e| format!("mkdir {}: {e}", dst.display()))?;
            }
        } else {
            fs::create_dir_all(dst).map_err(|e| format!("mkdir {}: {e}", dst.display()))?;
        }
        if let Some(slot) = self.slot.as_mut() {
            let rel = slot.rel(dst);
            let mirrored = mirrored
                || slot
                    .next
                    .get(&rel)
                    .is_some_and(|entry| entry.want == SlotWant::Dir(true));
            let entry = SlotEntry {
                want: SlotWant::Dir(mirrored),
                placed: Some(Placed::Dir),
            };
            slot.next.insert(rel, entry);
        }
        Ok(())
    }

    /// Place the link `want` at `dst` with `make` unless a warm slot already holds it; `true`
    /// when a link was created (`false`: kept, counted in `reused_links`).
    fn link_entry(
        &mut self,
        dst: &Path,
        want: SlotWant,
        make: impl FnOnce() -> Result<(), String>,
    ) -> Result<bool, String> {
        // A link is only ever reused with the exact target it was read back with.
        if self.reuse_slot_entry(dst, &want, || true)? {
            self.reused_links += 1;
            return Ok(false);
        }
        make()?;
        self.record_slot_entry(dst, want);
        Ok(true)
    }

    /// Copy `src` to the free path `dst`: `fs::copy` (a clone where supported) into a fresh
    /// workspace, a fresh-mtime byte copy ([`copy_fresh`]) into a warm slot, so Cargo
    /// re-fingerprints a file restored after a test changed it.
    fn copy_file(&self, src: &Path, dst: &Path, meta: &fs::Metadata) -> Result<(), String> {
        if self.warm() {
            copy_fresh(src, dst, meta)
        } else {
            fs::copy(src, dst)
                .map(drop)
                .map_err(|e| format!("copy {}: {e}", src.display()))
        }
    }

    /// Place a small untouched metadata file (Composer's `vendor/autoload.php` and
    /// `vendor/composer/`) as a `copied` file, or keep a warm slot's unchanged copy.
    fn copy_scaffold(&mut self, src: &Path, dst: &Path, meta: &fs::Metadata) -> Result<(), String> {
        let len = meta.len();
        self.admit(len)?;
        let want = SlotWant::Scaffold(FileStamp::of(meta), false);
        let same_bytes =
            || fs::symlink_metadata(dst).is_ok_and(|now| same_file_bytes(src, meta, dst, &now));
        if self.reuse_slot_entry(dst, &want, same_bytes)? {
            self.reused_files += 1;
            self.reused_bytes += len;
            return Ok(());
        }
        self.copy_file(src, dst, meta)?;
        self.copied_files += 1;
        self.copied_bytes += len;
        self.record_slot_entry(dst, want);
        Ok(())
    }

    /// Write the projected `text` at `ws/rel` as a brand-new file ([`write_new_file`]). A warm
    /// slot first makes every parent a real directory, and keeps its copy of a byte-identical
    /// file as it is (inode and mtime: Cargo sees no change).
    fn write_projected(&mut self, ws: &Path, rel: &str, text: &str) -> Result<(), String> {
        if self.slot.is_none() {
            return write_new_file(ws, rel, text);
        }
        if self.warm() {
            let parents: Vec<&Path> = Path::new(rel)
                .ancestors()
                .skip(1)
                .filter(|dir| !dir.as_os_str().is_empty())
                .collect();
            for dir in parents.into_iter().rev() {
                let known = self.slot.as_ref().is_some_and(|slot| {
                    slot.next
                        .get(dir)
                        .is_some_and(|entry| matches!(entry.want, SlotWant::Dir(_)))
                });
                if !known {
                    self.real_dir(&ws.join(dir), false)?;
                }
            }
        }
        let dst = ws.join(rel);
        let hash = sace_model::sha256_hex(text.as_bytes());
        let same_bytes =
            || fs::read(&dst).is_ok_and(|bytes| sace_model::sha256_hex(&bytes) == hash);
        let want = SlotWant::Projected(hash.clone());
        if self.reuse_slot_entry(&dst, &want, same_bytes)? {
            return Ok(());
        }
        write_new_file(ws, rel, text)?;
        self.record_slot_entry(&dst, want);
        Ok(())
    }

    /// Warm slot only: remove every entry of the workspace `ws` this run did not place
    /// ([`SlotRecorder::sweep`]).
    fn sweep_warm_slot(&mut self, ws: &Path) -> Result<(), String> {
        match self.slot.as_mut() {
            Some(slot) if slot.warm() => slot.sweep(ws),
            _ => Ok(()),
        }
    }
}

/// [`PreparedTestRun`] seen through its warm-slot builder (issue #216).
type PreparedWarmRun = PreparedTestRun;

impl PreparedWarmRun {
    /// [`Self::with_workspace_slot`] with the slot's [`WarmSlot`] state (issue #216): once a run
    /// on `dir` succeeded, the next one applies only its delta in place, keeping every untouched
    /// file and link the slot still holds unchanged, instead of re-staging the whole overlay
    /// ([`materialize_slot`]). `warm` must be `dir`'s own state, held exclusively with it.
    #[must_use]
    pub fn with_warm_workspace_slot(mut self, dir: &Path, warm: &WarmSlot) -> Self {
        self.workspace_slot = Some(dir.to_path_buf());
        self.warm_slot = Some(warm.clone());
        self
    }
}

/// [`RunTestsCall`] seen through its `sace-server` slot helpers (issue #216).
type SlottedRunTestsCall = RunTestsCall;

impl SlottedRunTestsCall {
    /// [`PreparedTestRun::with_warm_workspace_slot`] (a no-op on a refused call): `sace-server`
    /// runs every `run_tests` in its slot's warm stable workspace.
    #[must_use]
    pub fn with_warm_workspace_slot(mut self, dir: &Path, warm: &WarmSlot) -> Self {
        self.run = self.run.map(|run| run.with_warm_workspace_slot(dir, warm));
        self
    }

    /// Every program and argument this call runs (nothing on a refused call): the resolved
    /// command and its args (a `suite`'s command too), or every entry of a compound `commands`
    /// run. `sace-server` classifies the run by them, so `suite: "rust"` is a Cargo run.
    pub fn command_words(&self) -> impl Iterator<Item = &str> {
        let run = self.run.as_ref().ok();
        let single = run.filter(|run| run.batch.is_none()).map(|run| {
            std::iter::once(run.spec.command.as_str())
                .chain(run.spec.args.iter().map(String::as_str))
        });
        let batch = run
            .and_then(|run| run.batch.as_ref())
            .into_iter()
            .flat_map(|batch| batch.commands.iter())
            .flat_map(|(program, args)| {
                std::iter::once(program.as_str()).chain(args.iter().map(String::as_str))
            });
        single.into_iter().flatten().chain(batch)
    }
}

/// Issue #216: a WARM workspace slot applies only each run's delta in place. These pin that a
/// re-run copies and links nothing unchanged, that whatever the last command did is undone
/// (never through a link it left), that deleted files vanish and come back, that `repo_root`
/// drift is picked up, and that a run failing part-way leaves the next one cold.
#[cfg(all(test, unix))]
mod warm_slot_tests {
    use super::{
        Materialization, ScaffoldCaps, ScratchDir, SlotWorkspace, WarmSlot, materialize_slot,
    };
    use sace_model::Snapshot;
    use std::collections::{BTreeMap, BTreeSet};
    use std::fs;
    use std::io;
    use std::os::unix::fs::MetadataExt as _;
    use std::path::Path;

    const SOURCES: [&str; 3] = ["pkg/src/a.ts", "pkg/src/b.ts", "other/x.ts"];
    const EDIT: [(&str, &str); 1] = [("pkg/src/a.ts", "export const a = 2;\n")];

    fn put(root: &Path, rel: &str, text: &str) -> io::Result<()> {
        let path = root.join(rel);
        if let Some(dir) = path.parent() {
            fs::create_dir_all(dir)?;
        }
        fs::write(path, text)
    }

    /// `repo_root`: a package an edit touches (`pkg`), an untouched one (`other`) and docs.
    fn repo() -> io::Result<ScratchDir> {
        let repo = ScratchDir::create().map_err(io::Error::other)?;
        for (rel, text) in [
            ("Cargo.toml", "[workspace]\n"),
            ("pkg/package.json", "{}\n"),
            ("pkg/notes.txt", "notes\n"),
            ("pkg/src/a.ts", "export const a = 1;\n"),
            ("pkg/src/b.ts", "export const b = 1;\n"),
            ("other/package.json", "{}\n"),
            ("other/x.ts", "export const x = 1;\n"),
            ("docs/readme.md", "# docs\n"),
        ] {
            put(repo.path(), rel, text)?;
        }
        Ok(repo)
    }

    fn run(
        slot: &Path,
        root: &Path,
        warm: &WarmSlot,
        files: &[(&str, &str)],
        deleted: &[&str],
        caps: ScaffoldCaps,
    ) -> Result<SlotWorkspace, String> {
        let mut plan = Materialization::full(Snapshot::default(), &BTreeSet::new());
        plan.source_paths = SOURCES.iter().map(ToString::to_string).collect();
        let files: BTreeMap<String, String> = files
            .iter()
            .map(|(rel, text)| ((*rel).to_string(), (*text).to_string()))
            .collect();
        let deleted: BTreeSet<&str> = deleted.iter().copied().collect();
        materialize_slot(slot, Some(root), &plan, &files, &deleted, caps, Some(warm))
    }

    /// `path`'s text (`""` when it cannot be read: every caller compares it).
    fn read(path: &Path) -> String {
        fs::read_to_string(path).unwrap_or_default()
    }

    fn gone(path: &Path) -> bool {
        fs::symlink_metadata(path).is_err()
    }

    /// Every regular file under `dir` (never following links) by relative path.
    fn tree(dir: &Path) -> BTreeMap<String, String> {
        fn walk(root: &Path, dir: &Path, out: &mut BTreeMap<String, String>) {
            let Ok(entries) = fs::read_dir(dir) else {
                return;
            };
            for entry in entries.flatten() {
                let path = entry.path();
                let Ok(meta) = fs::symlink_metadata(&path) else {
                    continue;
                };
                if meta.is_dir() {
                    walk(root, &path, out);
                } else if meta.is_file()
                    && let Ok(rel) = path.strip_prefix(root)
                {
                    out.insert(rel.to_string_lossy().into_owned(), read(&path));
                }
            }
        }
        let mut out = BTreeMap::new();
        walk(dir, dir, &mut out);
        out
    }

    #[test]
    fn a_warm_rerun_keeps_every_unchanged_entry_and_copies_or_links_nothing() {
        let repo = repo().unwrap();
        let slots = ScratchDir::create().unwrap();
        let slot = slots.path().join("slot");
        let warm = WarmSlot::default();
        let caps = ScaffoldCaps::default();
        let cold = run(&slot, repo.path(), &warm, &EDIT, &[], caps).unwrap();
        assert_eq!(cold.sync.state, "cold");
        assert!(warm.is_warm(), "a successful run leaves the slot warm");
        assert_eq!(
            (
                cold.overlay.copied_files + cold.overlay.cloned_files,
                cold.overlay.linked_dirs
            ),
            (4, 2),
            "Cargo.toml, package.json, notes.txt and b.ts; docs/ and other/"
        );
        let b = cold.workspace.join("pkg/src/b.ts");
        let b_ino = fs::symlink_metadata(&b).unwrap().ino();

        let hot = run(&slot, repo.path(), &warm, &EDIT, &[], caps).unwrap();
        assert_eq!(hot.workspace, cold.workspace, "the workspace path moved");
        assert_eq!(hot.sync.state, "warm");
        assert_eq!(
            (
                hot.overlay.copied_files,
                hot.overlay.cloned_files,
                hot.overlay.hardlinked_files,
                hot.overlay.linked_dirs
            ),
            (0, 0, 0, 0),
            "a warm re-run copied or linked something unchanged"
        );
        assert_eq!((hot.sync.reused_files, hot.sync.reused_links), (4, 2));
        assert_eq!(
            (
                hot.sync.written_files,
                hot.sync.relinked,
                hot.sync.removed_entries
            ),
            (0, 0, 0)
        );
        assert_eq!(
            hot.sync.unchanged_files, 5,
            "4 scaffold files + projected a.ts"
        );
        assert_eq!(
            fs::symlink_metadata(&b).unwrap().ino(),
            b_ino,
            "b.ts was rewritten"
        );
        assert_eq!(
            read(&hot.workspace.join("pkg/src/a.ts")),
            "export const a = 2;\n"
        );
    }

    #[test]
    fn a_warm_run_undoes_what_the_last_command_did_without_following_its_links() {
        let repo = repo().unwrap();
        let before = tree(repo.path());
        let slots = ScratchDir::create().unwrap();
        let slot = slots.path().join("slot");
        let warm = WarmSlot::default();
        let caps = ScaffoldCaps::default();
        let ws = run(&slot, repo.path(), &warm, &EDIT, &[], caps)
            .unwrap()
            .workspace;
        // The last command rewrote, created and deleted files, swapped a mirrored dir for a link
        // out of the slot and a linked dir for a real one.
        let outside = ScratchDir::create().unwrap();
        put(outside.path(), "keep.txt", "outside\n").unwrap();
        fs::write(ws.join("pkg/notes.txt"), "mutated\n").unwrap();
        put(&ws, "pkg/artifact.txt", "artifact\n").unwrap();
        put(&ws, "pkg/out/bundle.js", "bundle\n").unwrap();
        fs::remove_file(ws.join("pkg/package.json")).unwrap();
        fs::remove_dir_all(ws.join("pkg/src")).unwrap();
        std::os::unix::fs::symlink(outside.path(), ws.join("pkg/src")).unwrap();
        fs::remove_file(ws.join("docs")).unwrap();
        put(&ws, "docs/junk.md", "junk\n").unwrap();

        let next = run(&slot, repo.path(), &warm, &EDIT, &[], caps).unwrap();
        assert_eq!(next.sync.state, "warm");
        assert_eq!(read(&ws.join("pkg/notes.txt")), "notes\n");
        assert_eq!(read(&ws.join("pkg/package.json")), "{}\n");
        assert_eq!(read(&ws.join("pkg/src/a.ts")), "export const a = 2;\n");
        assert_eq!(read(&ws.join("pkg/src/b.ts")), "export const b = 1;\n");
        assert!(
            fs::symlink_metadata(ws.join("pkg/src")).unwrap().is_dir(),
            "pkg/src is not a real dir again"
        );
        assert!(
            fs::symlink_metadata(ws.join("docs"))
                .unwrap()
                .file_type()
                .is_symlink(),
            "docs/ is not one link again"
        );
        assert_eq!(read(&ws.join("docs/readme.md")), "# docs\n");
        for stale in ["pkg/artifact.txt", "pkg/out"] {
            assert!(gone(&ws.join(stale)), "{stale} survived into the next run");
        }
        assert_eq!(
            tree(outside.path()),
            BTreeMap::from([("keep.txt".to_string(), "outside\n".to_string())]),
            "a write went through the link the last command left"
        );
        assert_eq!(tree(repo.path()), before, "repo_root was mutated");
        assert_eq!(
            next.overlay.copied_files + next.overlay.cloned_files,
            3,
            "notes.txt, package.json and b.ts are restored"
        );
        assert_eq!(next.overlay.linked_dirs, 1, "only docs/ is relinked");
        assert_eq!(next.sync.removed_entries, 2, "pkg/artifact.txt and pkg/out");
    }

    #[test]
    fn deleted_files_vanish_from_a_warm_slot_and_return_on_the_clean_base() {
        let repo = repo().unwrap();
        let slots = ScratchDir::create().unwrap();
        let slot = slots.path().join("slot");
        let warm = WarmSlot::default();
        let caps = ScaffoldCaps::default();
        let base = run(&slot, repo.path(), &warm, &[], &[], caps).unwrap();
        let ws = base.workspace;
        assert_eq!(read(&ws.join("pkg/src/b.ts")), "export const b = 1;\n");

        // A tx renames b.ts to c.ts.
        let renamed = [("pkg/src/c.ts", "export const b = 1;\n")];
        let tx = run(&slot, repo.path(), &warm, &renamed, &["pkg/src/b.ts"], caps).unwrap();
        assert_eq!(tx.sync.state, "warm");
        assert!(
            gone(&ws.join("pkg/src/b.ts")),
            "the deleted b.ts is still there"
        );
        assert_eq!(read(&ws.join("pkg/src/c.ts")), "export const b = 1;\n");

        let again = run(&slot, repo.path(), &warm, &[], &[], caps).unwrap();
        assert_eq!(again.sync.state, "warm");
        assert_eq!(read(&ws.join("pkg/src/b.ts")), "export const b = 1;\n");
        assert!(
            gone(&ws.join("pkg/src/c.ts")),
            "the tx's c.ts leaked into the base run"
        );
        assert!(repo.path().join("pkg/src/b.ts").is_file());
        assert!(gone(&repo.path().join("pkg/src/c.ts")));
    }

    #[test]
    fn a_repo_root_file_changed_since_the_last_run_is_copied_again() {
        let repo = repo().unwrap();
        let slots = ScratchDir::create().unwrap();
        let slot = slots.path().join("slot");
        let warm = WarmSlot::default();
        let caps = ScaffoldCaps::default();
        let ws = run(&slot, repo.path(), &warm, &EDIT, &[], caps)
            .unwrap()
            .workspace;
        fs::write(
            repo.path().join("pkg/notes.txt"),
            "notes, edited upstream\n",
        )
        .unwrap();
        let next = run(&slot, repo.path(), &warm, &EDIT, &[], caps).unwrap();
        assert_eq!(read(&ws.join("pkg/notes.txt")), "notes, edited upstream\n");
        assert_eq!((next.overlay.copied_files, next.sync.reused_files), (1, 3));
    }

    #[test]
    fn a_warm_run_that_fails_part_way_leaves_the_next_one_cold() {
        let repo = repo().unwrap();
        let slots = ScratchDir::create().unwrap();
        let slot = slots.path().join("slot");
        let warm = WarmSlot::default();
        run(
            &slot,
            repo.path(),
            &warm,
            &EDIT,
            &[],
            ScaffoldCaps::default(),
        )
        .unwrap();
        let tight = ScaffoldCaps {
            max_files: 1,
            ..ScaffoldCaps::default()
        };
        let Err(err) = run(&slot, repo.path(), &warm, &EDIT, &[], tight) else {
            panic!("a run over the scaffold cap succeeded");
        };
        assert!(err.contains("scaffold cap"), "{err}");
        assert!(!warm.is_warm(), "a failed run left its manifest behind");
        let next = run(
            &slot,
            repo.path(),
            &warm,
            &EDIT,
            &[],
            ScaffoldCaps::default(),
        )
        .unwrap();
        assert_eq!(next.sync.state, "cold");
        assert_eq!(read(&next.workspace.join("pkg/notes.txt")), "notes\n");
        assert_eq!(
            read(&next.workspace.join("pkg/src/a.ts")),
            "export const a = 2;\n"
        );
        assert!(warm.is_warm());
    }

    #[test]
    fn a_same_length_rewrite_right_after_a_run_is_still_undone() {
        let repo = repo().unwrap();
        let slots = ScratchDir::create().unwrap();
        let slot = slots.path().join("slot");
        let warm = WarmSlot::default();
        let caps = ScaffoldCaps::default();
        for round in 0..3 {
            let ws = run(&slot, repo.path(), &warm, &EDIT, &[], caps)
                .unwrap()
                .workspace;
            assert_eq!(read(&ws.join("pkg/notes.txt")), "notes\n", "round {round}");
            assert_eq!(
                read(&ws.join("pkg/src/a.ts")),
                "export const a = 2;\n",
                "round {round}"
            );
            // At once, likely within the run's last timestamp tick: same lengths, same inodes.
            fs::write(ws.join("pkg/notes.txt"), "NOTES\n").unwrap();
            fs::write(ws.join("pkg/src/a.ts"), "export const a = 9;\n").unwrap();
        }
    }
}

/// What a warm slot's last successful run placed ([`WarmSlot`]), and the filesystem time its
/// apply finished ([`applied_at`]). An entry stamped at or after `racy_from` may have been
/// rewritten within the same timestamp tick, leaving every stamp field equal (like git's "racy"
/// index entries), so its bytes are compared before it is reused.
#[derive(Debug, Clone, Default)]
struct SlotManifest {
    entries: BTreeMap<PathBuf, SlotEntry>,
    racy_from: Option<std::time::SystemTime>,
}

/// The filesystem's "now" once a slot run is fully applied: the mtime of a fresh marker file next
/// to the slot `parent/name` (`None` when it cannot be written: every file then counts as racy).
fn applied_at(parent: &Path, name: &std::ffi::OsStr) -> Option<std::time::SystemTime> {
    let marker = parent.join(format!(".{}.applied", name.to_string_lossy()));
    fs::remove_file(&marker).ok();
    fs::File::create_new(&marker)
        .and_then(|file| file.metadata())
        .and_then(|meta| meta.modified())
        .ok()
}

/// A committed Git artifact below an otherwise isolated build-output directory.
struct TrackedBuildInput {
    path: String,
    output_dir: String,
    oid: String,
    executable: bool,
}

/// Read the backing checkout's committed tree and objects without inheriting a client Git override.
fn build_input_git(root: &Path) -> Command {
    let mut git = sace_host::command("git");
    git.arg("-C").arg(root);
    for key in [
        "GIT_DIR",
        "GIT_WORK_TREE",
        "GIT_INDEX_FILE",
        "GIT_COMMON_DIR",
    ] {
        git.env_remove(key);
    }
    git.env("GIT_OPTIONAL_LOCKS", "0")
        .env("GIT_TERMINAL_PROMPT", "0")
        .env("GIT_NO_LAZY_FETCH", "1")
        .env("GIT_NO_REPLACE_OBJECTS", "1");
    git
}

/// Find regular assets committed below build-output paths. Read HEAD, rather than the index
/// or checkout, so staged and local generated artifacts do not become test inputs.
fn tracked_build_inputs(root: &Path) -> Vec<TrackedBuildInput> {
    let Ok(output) = build_input_git(root)
        .args(["ls-tree", "-rz", "HEAD", "--", "."])
        .output()
    else {
        return Vec::new();
    };
    if !output.status.success() {
        return Vec::new();
    }
    output
        .stdout
        .split(|byte| *byte == 0)
        .filter_map(|entry| {
            let (meta, path) = std::str::from_utf8(entry).ok()?.split_once('\t')?;
            if validate_container_path(path).is_err()
                || path.split('/').any(|name| SKIP_DIRS.contains(&name))
                || path.rsplit('/').next().is_some_and(is_store_file)
            {
                return None;
            }
            let mut fields = meta.split_ascii_whitespace();
            let (mode, kind, oid) = (fields.next()?, fields.next()?, fields.next()?);
            if !matches!(mode, "100644" | "100755")
                || kind != "blob"
                || !matches!(oid.len(), 40 | 64)
                || !oid.bytes().all(|byte| byte.is_ascii_hexdigit())
            {
                return None;
            }
            let output_dir = Path::new(path)
                .ancestors()
                .skip(1)
                .filter(|dir| {
                    dir.file_name()
                        .and_then(std::ffi::OsStr::to_str)
                        .is_some_and(|name| BUILD_OUTPUT_DIRS.contains(&name))
                })
                .last()?;
            Some(TrackedBuildInput {
                path: path.to_owned(),
                output_dir: output_dir.to_str()?.to_owned(),
                oid: oid.to_owned(),
                executable: mode == "100755",
            })
        })
        .collect()
}

/// Record committed inputs in the slot manifest and stream only the blobs that need copying.
/// Every copy is independent of the checkout and consumes the normal scaffold budget.
fn copy_tracked_build_inputs(
    root: &Path,
    ws: &Path,
    inputs: &[TrackedBuildInput],
    owned: &BTreeSet<&str>,
    overlay: &mut Overlay,
) -> Result<(), String> {
    use std::io::{BufRead, BufReader, Read as _};
    use std::process::Stdio;

    let mut missing = Vec::new();
    for input in inputs
        .iter()
        .filter(|input| !owned.contains(input.path.as_str()))
    {
        let parents: Vec<&Path> = Path::new(&input.path)
            .ancestors()
            .skip(1)
            .filter(|dir| !dir.as_os_str().is_empty())
            .collect();
        for dir in parents.into_iter().rev() {
            let known = overlay.slot.as_ref().is_some_and(|slot| {
                slot.next
                    .get(dir)
                    .is_some_and(|entry| matches!(entry.want, SlotWant::Dir(_)))
            });
            if !known {
                overlay.real_dir(&ws.join(dir), false)?;
            }
        }
        let dest = ws.join(&input.path);
        let want = SlotWant::BuildInput(input.oid.clone(), input.executable);
        // A timestamp-racy copy is refreshed from the blob instead of trusting its stamp.
        if overlay.reuse_slot_entry(&dest, &want, || false)? {
            let len = fs::symlink_metadata(&dest)
                .map_err(|e| format!("stat tracked build input {}: {e}", input.path))?
                .len();
            overlay.admit(len)?;
            overlay.reused_files += 1;
            overlay.reused_bytes += len;
        } else {
            missing.push((input, dest, want));
        }
    }
    if missing.is_empty() {
        return Ok(());
    }
    let mut git = build_input_git(root)
        .args(["cat-file", "--batch"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .map_err(|e| format!("read tracked build inputs: {e}"))?;
    let mut input_pipe = git.stdin.take().ok_or("missing Git input pipe")?;
    let mut output = BufReader::new(git.stdout.take().ok_or("missing Git output pipe")?);
    let result: Result<(), String> = (|| {
        for (input, dest, want) in missing {
            let copy = || -> Result<(), String> {
                writeln!(input_pipe, "{}", input.oid).map_err(|e| e.to_string())?;
                let mut header = String::new();
                output.read_line(&mut header).map_err(|e| e.to_string())?;
                let mut fields = header.split_ascii_whitespace();
                if fields.next() != Some(input.oid.as_str()) || fields.next() != Some("blob") {
                    return Err("Git did not return the committed blob".into());
                }
                let len = fields
                    .next()
                    .and_then(|field| field.parse::<u64>().ok())
                    .ok_or("Git did not return a valid blob size")?;
                overlay.admit(len)?;

                let mut file = fs::File::create_new(&dest).map_err(|e| e.to_string())?;
                let copied = std::io::copy(&mut output.by_ref().take(len), &mut file)
                    .map_err(|e| e.to_string())?;
                let mut separator = [0];
                if copied != len
                    || output.read_exact(&mut separator).is_err()
                    || separator != [b'\n']
                {
                    return Err("Git returned an incomplete blob".into());
                }
                #[cfg(unix)]
                if input.executable {
                    use std::os::unix::fs::PermissionsExt as _;
                    file.set_permissions(fs::Permissions::from_mode(0o755))
                        .map_err(|e| e.to_string())?;
                }
                overlay.copied_files += 1;
                overlay.copied_bytes += len;
                overlay.record_slot_entry(&dest, want);
                Ok(())
            };
            copy().map_err(|e| format!("copy tracked build input {}: {e}", input.path))?;
        }
        Ok(())
    })();
    drop(input_pipe);
    if result.is_err() {
        let _ = git.kill();
    }
    let status = git
        .wait()
        .map_err(|e| format!("wait for Git build inputs: {e}"));
    result?;
    if !status?.success() {
        return Err("Git failed while reading tracked build inputs".into());
    }
    Ok(())
}
