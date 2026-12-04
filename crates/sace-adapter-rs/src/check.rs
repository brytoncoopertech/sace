//! `validate_scoped`: fast `syn` checks, then a real type check of the crate with the overlay
//! projected in. Every error is mapped back to `symbol_id:line` via the `SymbolMap`; anything
//! unexpected fails closed with a diagnostic.
//!
//! Engines (`SACE_RS_ENGINE`, or a per-request `engine` param):
//! - `auto` (default) / `rustc`: direct `rustc` replay of the flags captured from Cargo
//!   (`rustc_direct.rs`), re-captured through `cargo check` whenever the dependency fingerprint
//!   moves. `StaticSound`, borrowck included.
//! - `cargo`: plain `cargo check --message-format=json` (the differential oracle).
//! - `ra`: warm `rust-analyzer` (`ra_daemon.rs`). Fast incremental *type checking* only (no
//!   borrowck / const-eval / rustc-only lints): reported as `TypecheckOnly`. Every daemon fault,
//!   untrusted diagnostic or not-ready state escalates to direct `rustc`.
//! - `hybrid`: warm RA first (fast rejects), then direct `rustc` certifies every RA-clean edit, so
//!   rustc-only errors (borrowck `E0382`, …) can never slip through. `StaticSound`.

use crate::extract::{parse_single_item, surface_for};
use crate::import;
use crate::model::SnapshotExt as _;
use crate::model::{Diagnostic, Snapshot, sha256_hex};
use crate::project::{Projection, locate, project_with};
use crate::ra_daemon::{self, RaConfig, RaDaemon, RaError};
use crate::resolve::{base_name, body_display_base, module_key_for_path, normalize_rel, path_attr};
use crate::rustc_direct::{self, FlagCache};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

pub(crate) const ADAPTER_SYM: &str = "__adapter__";
pub(crate) const CRATE_SYM: &str = "__crate__";

/// The one place this sidecar reads a clock: timeouts and reported latencies only (never
/// snapshot, hash or verdict state).
#[allow(
    clippy::disallowed_methods,
    reason = "sidecar timeouts and latency reporting; no deterministic engine state"
)]
pub(crate) fn monotonic_now() -> Instant {
    Instant::now()
}

#[allow(
    clippy::disallowed_methods,
    reason = "mtime bump that forces cargo to re-run rustc for a capture"
)]
fn wall_now() -> SystemTime {
    SystemTime::now()
}

/// Start of the latest `cargo check` over any mirror in this process, in nanoseconds since the
/// Unix epoch (#284). Cargo stamps a unit's dep-info with its build start and re-runs rustc only
/// for sources strictly newer than that, so a changed mirror file must land past it.
static LAST_MIRROR_MTIME: AtomicU64 = AtomicU64::new(0);

fn epoch_nanos(time: SystemTime) -> u64 {
    time.duration_since(UNIX_EPOCH)
        .map_or(0, |d| u64::try_from(d.as_nanos()).unwrap_or(u64::MAX))
}

/// Raise [`LAST_MIRROR_MTIME`] to now: a `cargo check` is about to start.
fn note_cargo_start() {
    LAST_MIRROR_MTIME.fetch_max(epoch_nanos(wall_now()), Ordering::Relaxed);
}

/// Set `path`'s mtime (write handle first; a read-only mirror file still has an owner handle).
fn set_mtime(path: &Path, time: SystemTime) -> bool {
    fs::File::options()
        .write(true)
        .open(path)
        .or_else(|_| fs::File::open(path))
        .and_then(|file| file.set_modified(time))
        .is_ok()
}

/// Make the changed (rewritten or touched) mirror file `path` look changed to cargo (#284): its
/// mtime must end strictly past its `previous` mtime and the [`LAST_MIRROR_MTIME`] watermark.
/// A filesystem with 1-2 s mtime granularity, a same-second rewrite or a clock step can leave it
/// at or before either, and cargo would then replay a stale verdict for new content: it is then
/// bumped to the next whole second past the later of the two. Unchanged files are never passed.
fn ensure_mtime_advanced(path: &Path, previous: Option<SystemTime>) {
    let watermark = UNIX_EPOCH + Duration::from_nanos(LAST_MIRROR_MTIME.load(Ordering::Relaxed));
    advance_mtime_past(path, previous, watermark);
}

/// [`ensure_mtime_advanced`] against an explicit `watermark`.
fn advance_mtime_past(path: &Path, previous: Option<SystemTime>, watermark: SystemTime) {
    let Ok(current) = fs::metadata(path).and_then(|meta| meta.modified()) else {
        return;
    };
    let floor = previous.map_or(watermark, |previous| previous.max(watermark));
    if current > floor {
        return;
    }
    let seconds = floor.duration_since(UNIX_EPOCH).map_or(0, |d| d.as_secs());
    set_mtime(
        path,
        UNIX_EPOCH + Duration::from_secs(seconds.saturating_add(1)),
    );
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Engine {
    Auto,
    Rustc,
    Ra,
    Hybrid,
    Cargo,
}

impl Engine {
    pub(crate) fn parse(s: &str) -> Option<Self> {
        match s.trim().to_ascii_lowercase().as_str() {
            "" | "auto" => Some(Engine::Auto),
            "rustc" => Some(Engine::Rustc),
            "ra" | "rust-analyzer" => Some(Engine::Ra),
            "hybrid" => Some(Engine::Hybrid),
            "cargo" => Some(Engine::Cargo),
            _ => None,
        }
    }

    /// Per-request `engine` param, else `SACE_RS_ENGINE`, else `auto`.
    pub(crate) fn select(param: Option<&str>) -> Result<Self, String> {
        let raw = match param {
            Some(p) => p.to_string(),
            None => std::env::var("SACE_RS_ENGINE").unwrap_or_default(),
        };
        Engine::parse(&raw).ok_or_else(|| {
            format!("unknown Rust validation engine `{raw}` (expected auto|rustc|ra|hybrid|cargo)")
        })
    }

    pub(crate) fn name(self) -> &'static str {
        match self {
            Engine::Auto => "auto",
            Engine::Rustc => "rustc",
            Engine::Ra => "ra",
            Engine::Hybrid => "hybrid",
            Engine::Cargo => "cargo",
        }
    }
}

/// Everything `validate_scoped` reports besides the diagnostics themselves.
#[derive(Debug)]
pub(crate) struct Validation {
    pub diagnostics: Vec<Diagnostic>,
    pub engine: Engine,
    /// What actually produced the verdict: `syn`, `cargo`, `cargo-capture`, `rustc-direct`, `ra`,
    /// `ra+rustc-direct`, `ra+cargo-capture`.
    pub backend: String,
    pub soundness: &'static str,
    pub backend_ms: u128,
    pub ra_ms: Option<u128>,
    pub rustc_ms: Option<u128>,
    /// RA was asked but the verdict came from rustc (fault / not ready / untrusted).
    pub escalated: bool,
    pub note: Option<String>,
    pub ra_fault: Option<String>,
    pub ra_pid: Option<u32>,
    pub ra_rss_kib: Option<u64>,
    pub ra_requests: Option<u64>,
    pub ra_open_docs: Option<usize>,
    pub ra_stale_discarded: Option<u64>,
    /// Test, bench and example targets were checked too (`--all-targets`).
    pub all_targets: bool,
    /// The Cargo manifest dir of every group that was checked.
    pub manifest_dirs: Vec<String>,
    /// Workspace packages checked with `-p` (affected subgraph), or `None` when the whole
    /// workspace (`--workspace`) or a single standalone crate was checked.
    pub packages: Option<Vec<String>>,
}

impl Validation {
    fn new(engine: Engine) -> Self {
        Self {
            diagnostics: Vec::new(),
            engine,
            backend: "syn".into(),
            soundness: "StaticSound",
            backend_ms: 0,
            ra_ms: None,
            rustc_ms: None,
            escalated: false,
            note: None,
            ra_fault: None,
            ra_pid: None,
            ra_rss_kib: None,
            ra_requests: None,
            ra_open_docs: None,
            ra_stale_discarded: None,
            all_targets: false,
            manifest_dirs: Vec::new(),
            packages: None,
        }
    }

    pub(crate) fn to_json(&self) -> Value {
        json!({
            "diagnostics": self.diagnostics,
            "engine": self.engine.name(),
            "backend": self.backend,
            "soundness": self.soundness,
            "backend_ms": u64::try_from(self.backend_ms).unwrap_or(u64::MAX),
            // Kept for older clients: the wall time of whatever backend ran.
            "cargo_ms": u64::try_from(self.backend_ms).unwrap_or(u64::MAX),
            "ra_ms": self.ra_ms.map(|v| u64::try_from(v).unwrap_or(u64::MAX)),
            "rustc_ms": self.rustc_ms.map(|v| u64::try_from(v).unwrap_or(u64::MAX)),
            "escalated": self.escalated,
            "note": self.note,
            "ra_fault": self.ra_fault,
            "ra_pid": self.ra_pid,
            "ra_rss_kib": self.ra_rss_kib,
            "ra_requests": self.ra_requests,
            "ra_open_docs": self.ra_open_docs,
            "ra_stale_discarded": self.ra_stale_discarded,
            "all_targets": self.all_targets,
            "manifest_dirs": self.manifest_dirs,
            "packages": self.packages,
        })
    }
}

#[derive(Debug)]
struct RaSlot {
    key: String,
    daemon: RaDaemon,
}

#[derive(Default)]
pub(crate) struct CheckState {
    /// Import roots and the `cargo metadata` cache of the `cargo check` side. The AST side
    /// (import, analysis, move planning) keeps its OWN [`MetaCache`], so it never waits on this
    /// state (and on a running `cargo check`).
    pub(crate) meta: MetaCache,
    /// Explicit scratch root of this adapter instance (a registry slot's private dir), else
    /// `SACE_RS_SCRATCH_DIR`, else a per-process temp dir.
    pub(crate) scratch_dir: Option<PathBuf>,
    /// Explicit Cargo target root of this adapter instance, else `SACE_RS_TARGET_DIR`, else a
    /// shared temp dir.
    pub(crate) target_dir: Option<PathBuf>,
    /// `container_id` -> `path_meta` of every Rust container seen, so a container deleted from
    /// a later snapshot (`delete_container`) can still be routed and removed from the mirror.
    ctr_paths: BTreeMap<String, String>,
    /// Per-process scratch parent directories created when `SACE_RS_SCRATCH_DIR` is unset;
    /// removed on drop so concurrent adapter processes stay isolated without leaking temp space.
    owned_scratches: BTreeSet<PathBuf>,
    /// Overlay paths written into each scratch dir on the previous run.
    last_overlay: BTreeMap<PathBuf, BTreeSet<String>>,
    /// Cargo manifests found when the scratch tree was seeded, keyed by the mirror root.
    mirrored_manifests: BTreeMap<PathBuf, BTreeSet<String>>,
    /// Last overlay checksums and the original source roots of snapshot mirrors.
    snapshot_mirrors: BTreeMap<PathBuf, SnapshotMirrorFiles>,
    /// Hash of the workspace `Cargo.lock` last copied into each scratch dir. Cargo trims that copy
    /// to the mirrored package on every run; re-copying it each call would make every check
    /// re-resolve and every direct-rustc fingerprint stale.
    lock_source: BTreeMap<PathBuf, String>,
    /// Last whole-file `syn` verdict per projected path (`None` = parses), reused while the text
    /// is byte-identical so only edited files are re-parsed.
    parse_memo: BTreeMap<String, (String, Option<(u32, String)>)>,
    /// Captured direct-`rustc` flags (bounded LRU).
    flags: FlagCache,
    /// The (single) warm rust-analyzer daemon.
    ra: Option<RaSlot>,
}

impl std::fmt::Debug for CheckState {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("CheckState")
            .field("roots", &self.meta.roots)
            .finish_non_exhaustive()
    }
}

impl Drop for CheckState {
    fn drop(&mut self) {
        if let Some(slot) = self.ra.take() {
            slot.daemon.shutdown();
        }
        for dir in &self.owned_scratches {
            let _ = fs::remove_dir_all(dir);
        }
    }
}

impl CheckState {
    pub(crate) fn note_root(&mut self, root: &Path) {
        self.meta.note_root(root);
    }

    /// Whether the scratch root is explicit (shared by every check of this instance and kept),
    /// rather than a per-process temp dir removed on drop.
    fn explicit_scratch(&self) -> bool {
        self.scratch_dir.is_some() || std::env::var_os("SACE_RS_SCRATCH_DIR").is_some()
    }

    /// The scratch root: [`Self::scratch_dir`], else `SACE_RS_SCRATCH_DIR`, else a temp dir.
    fn scratch_root(&self) -> PathBuf {
        configured_dir(
            self.scratch_dir.as_deref(),
            "SACE_RS_SCRATCH_DIR",
            "scratch",
        )
    }

    /// The Cargo target root: [`Self::target_dir`], else `SACE_RS_TARGET_DIR`, else a temp dir.
    fn target_root(&self) -> PathBuf {
        configured_dir(self.target_dir.as_deref(), "SACE_RS_TARGET_DIR", "target")
    }
}

/// Import roots plus the `cargo metadata` / workspace-membership cache. Cheap to keep twice:
/// the `cargo check` side owns one inside [`CheckState`], the AST side owns another, so a
/// parse, an analysis or a move plan never waits for a running `cargo check`.
#[derive(Debug, Default)]
pub(crate) struct MetaCache {
    /// Import roots seen by this adapter (canonical), most recent last.
    pub(crate) roots: Vec<PathBuf>,
    /// `cargo metadata` per manifest dir, keyed by the [`membership_key`] of its manifests.
    metadata: BTreeMap<PathBuf, (String, Value)>,
    /// Package dir -> (its Cargo workspace root (canonical), [`membership_key`] at the time),
    /// learned from `cargo metadata`: one metadata call answers every member of that workspace,
    /// and an edited `members` / `exclude` (or a new outer `[workspace]`) invalidates the entry.
    ws_of: BTreeMap<PathBuf, (PathBuf, String)>,
    /// Snapshot-mirror root -> the build-inputs key of its graph-backed manifests
    /// ([`SnapshotMirrorFiles::build_inputs_key`]), part of every [`membership_key`] below it.
    mirror_keys: BTreeMap<PathBuf, String>,
}

impl MetaCache {
    pub(crate) fn note_root(&mut self, root: &Path) {
        let root = fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
        self.roots.retain(|r| r != &root);
        self.roots.push(root);
    }
}

fn diag(symbol_id: &str, line: u32, message: String, suggestion: Option<String>) -> Diagnostic {
    Diagnostic {
        symbol_id: symbol_id.to_string(),
        line: line.max(1),
        message,
        suggestion,
    }
}

/// Phase 1: per-symbol syntax, single-item, name and contract consistency checks.
fn syntactic_checks(snap: &Snapshot, to_check: &BTreeSet<String>) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    for sid in to_check {
        let Some(sv) = snap.symbols.get(sid) else {
            continue;
        };
        if !sv.alive || sv.language != "rust" || sv.kind == "verbatim_file" {
            continue;
        }
        let details = if sv.parent_id.is_some() {
            crate::extract::parse_impl_member(&sv.body).map(|item| {
                let name = crate::extract::impl_member_info(&item).map(|(info, _)| info.name);
                (name, crate::extract::impl_member_surface(&sv.body, &item))
            })
        } else {
            parse_single_item(&sv.body)
                .map(|item| (body_display_base(&item), surface_for(&sv.body)))
        };
        let (name, surface) = match details {
            Ok(details) => details,
            Err((line, msg)) => {
                out.push(diag(sid, line, msg, None));
                continue;
            }
        };
        if let Some(name) = name
            && name != base_name(&sv.display_name)
        {
            out.push(diag(
                sid,
                1,
                format!(
                    "body defines `{name}` but the symbol's display_name is `{}`",
                    sv.display_name
                ),
                Some(
                    "rename via the symbol's display_name instead of editing the item name".into(),
                ),
            ));
        }
        // A contract recorded before boundary lines existed (same native face) is not stale.
        if surface != sv.contract.surface
            && crate::bridges::strip_lines(&surface) != sv.contract.surface
        {
            out.push(diag(
                sid,
                1,
                format!("stale contract: the body's public face is `{surface}` but the recorded contract is `{}`", sv.contract.surface),
                Some(format!("set contract_surface to: {surface}")),
            ));
        }
    }
    out
}

fn rust_containers(snap: &Snapshot) -> impl Iterator<Item = &crate::model::Container> {
    snap.containers.values().filter(|c| c.language == "rust")
}

/// Pick the import root whose files best match the snapshot's containers.
pub(crate) fn pick_root(roots: &[PathBuf], snap: &Snapshot) -> Option<PathBuf> {
    let mut cands: Vec<PathBuf> = roots.to_vec();
    if let Ok(env_root) = std::env::var("SACE_REPO_ROOT") {
        let p = fs::canonicalize(&env_root).unwrap_or_else(|_| PathBuf::from(env_root));
        cands.retain(|r| r != &p);
        cands.push(p);
    }
    let mut best: Option<(usize, PathBuf)> = None;
    for r in cands.iter().rev() {
        let score = rust_containers(snap)
            .filter(|c| r.join(&c.path_meta).is_file())
            .count();
        if score > 0 && best.as_ref().is_none_or(|(s, _)| score > *s) {
            best = Some((score, r.clone()));
        }
    }
    if best.is_some() {
        return best.map(|(_, r)| r);
    }
    if snap
        .containers
        .values()
        .any(|c| is_cargo_manifest(&c.path_meta))
    {
        return cands.into_iter().last();
    }
    // Fallback for transactions touching ONLY newly created SACE-only files that do not yet exist
    // on disk: pick the candidate root whose existing ancestor directories contain a Cargo.toml
    // for those paths.
    for r in cands.iter().rev() {
        let score = rust_containers(snap)
            .filter(|c| has_manifest_ancestor(r, &r.join(&c.path_meta)))
            .count();
        if score > 0 && best.as_ref().is_none_or(|(s, _)| score > *s) {
            best = Some((score, r.clone()));
        }
    }
    best.map(|(_, r)| r)
}

fn has_manifest_ancestor(root: &Path, file: &Path) -> bool {
    let mut cur = file.parent();
    while let Some(dir) = cur {
        if dir.join("Cargo.toml").is_file() {
            return true;
        }
        if dir == root {
            break;
        }
        cur = dir.parent();
    }
    false
}

/// Canonical Cargo workspace root of the package in `pkg_dir`, exactly as Cargo resolves it
/// (`members` globs, `exclude`, a standalone `[workspace]`, `package.workspace`).
fn workspace_root_of(state: &mut MetaCache, pkg_dir: &Path) -> Result<PathBuf, String> {
    if let Some((ws, key)) = state.ws_of.get(pkg_dir)
        && *key == membership_key(state, pkg_dir, ws)
    {
        return Ok(ws.clone());
    }
    let meta = metadata(state, pkg_dir)?;
    let canon = |p: &str| fs::canonicalize(p).unwrap_or_else(|_| PathBuf::from(p));
    let ws = canon(meta["workspace_root"].as_str().unwrap_or(""));
    for pkg in meta["packages"].as_array().into_iter().flatten() {
        if let Some(dir) = pkg["manifest_path"]
            .as_str()
            .map(canon)
            .and_then(|m| m.parent().map(Path::to_path_buf))
        {
            let key = membership_key(state, &dir, &ws);
            state.ws_of.insert(dir, (ws.clone(), key));
        }
    }
    let key = membership_key(state, pkg_dir, &ws);
    state.ws_of.insert(pkg_dir.to_path_buf(), (ws.clone(), key));
    Ok(ws)
}

/// The manifest dir that validates `file` (an absolute path under the import `root`):
/// - the legacy manifest (nearest `Cargo.toml` at or above the import root) when the file lives
///   below it in the SAME Cargo workspace — so a member-crate import keeps its fast package-only
///   mirror (with `[workspace.lints]` and `[patch]` carried into the synthesized manifest);
/// - otherwise the file's own Cargo workspace root (a nested standalone `[workspace]` or an
///   `exclude`d sub-workspace), resolved by Cargo itself;
/// - otherwise (a package whose workspace root does not contain it) the package dir.
///
/// A package Cargo cannot place falls back to its own dir to report Cargo's error.
fn manifest_for_file(
    state: &mut MetaCache,
    legacy: Option<&Path>,
    file: &Path,
) -> Result<PathBuf, String> {
    let pkg_dir = file
        .parent()
        .and_then(find_manifest_dir)
        .ok_or_else(|| format!("no Cargo.toml above {}", file.display()))?;
    let Ok(ws) = workspace_root_of(state, &pkg_dir) else {
        return Ok(pkg_dir);
    };
    if let Some(l) = legacy
        && file.starts_with(l)
        && workspace_root_of(state, l).ok().as_ref() == Some(&ws)
    {
        return Ok(l.to_path_buf());
    }
    if file.starts_with(&ws) {
        Ok(ws)
    } else {
        Ok(pkg_dir)
    }
}

/// Does this body only compile under `cfg(test)` (or contain test functions)? Then cargo must
/// check the test targets too, or a test-only error is accepted.
fn mentions_test_cfg(body: &str) -> bool {
    if ["#[test]", "::test]", "::test("]
        .iter()
        .any(|p| body.contains(p))
    {
        return true;
    }
    let mut rest = body;
    while let Some(i) = rest.find("cfg") {
        rest = &rest[i + 3..];
        let tail = rest.strip_prefix("_attr").unwrap_or(rest).trim_start();
        let Some(inner) = tail.strip_prefix('(') else {
            continue;
        };
        let mut depth = 1usize;
        let mut end = inner.len();
        for (j, c) in inner.char_indices() {
            match c {
                '(' => depth += 1,
                ')' => {
                    depth -= 1;
                    if depth == 0 {
                        end = j;
                        break;
                    }
                }
                _ => {}
            }
        }
        if inner[..end]
            .split(|c: char| !(c.is_alphanumeric() || c == '_'))
            .any(|w| w == "test")
        {
            return true;
        }
    }
    false
}

/// `SACE_RS_ALL_TARGETS`: `1`/`true`/`on` always checks every target, `0`/`false`/`off` never
/// does, unset (or anything else) decides per call ([`needs_all_targets`]).
fn all_targets_override() -> Option<bool> {
    match std::env::var("SACE_RS_ALL_TARGETS")
        .unwrap_or_default()
        .trim()
        .to_ascii_lowercase()
        .as_str()
    {
        "1" | "true" | "yes" | "on" => Some(true),
        "0" | "false" | "no" | "off" => Some(false),
        _ => None,
    }
}

/// Test, bench and example files are only compiled by cargo with `--all-targets`.
fn in_aux_target(file: &Path) -> bool {
    let Some(pkg) = file.parent().and_then(find_manifest_dir) else {
        return false;
    };
    file.strip_prefix(&pkg)
        .map(|r| r.to_string_lossy().replace('\\', "/"))
        .is_ok_and(|r| is_aux_target_file(&r))
}

fn find_manifest_dir(root: &Path) -> Option<PathBuf> {
    let mut cur = Some(root);
    while let Some(d) = cur {
        if d.join("Cargo.toml").is_file() {
            return Some(d.to_path_buf());
        }
        cur = d.parent();
    }
    None
}

pub(crate) fn cargo_bin() -> String {
    std::env::var("SACE_CARGO")
        .or_else(|_| std::env::var("CARGO"))
        .unwrap_or_else(|_| "cargo".into())
}

/// A parent `cargo test`'s per-package environment must never leak into nested cargo / RA runs.
pub(crate) const CARGO_ENV_SCRUB: &[&str] = &[
    "CARGO_MANIFEST_DIR",
    "CARGO_PKG_NAME",
    "CARGO_PRIMARY_PACKAGE",
    "CARGO_CRATE_NAME",
    "CARGO_TARGET_DIR",
    "CARGO_BUILD_TARGET_DIR",
];

fn cargo_cmd() -> Command {
    let mut cmd = background_command(cargo_bin());
    for k in CARGO_ENV_SCRUB {
        cmd.env_remove(k);
    }
    if let Some(jobs) = default_build_jobs(
        std::env::var("CARGO_BUILD_JOBS").ok().as_deref(),
        std::env::var("SACE_CARGO_JOBS").ok().as_deref(),
        available_cores(),
    ) {
        cmd.env("CARGO_BUILD_JOBS", jobs);
    }
    cmd.stdin(Stdio::null());
    cmd
}

/// Logical cores this process may use (1 when unknown).
pub(crate) fn available_cores() -> usize {
    std::thread::available_parallelism().map_or(1, std::num::NonZeroUsize::get)
}

/// `CARGO_BUILD_JOBS` to set on a background cargo run, or `None` to leave the environment alone.
/// An explicit, non-empty `CARGO_BUILD_JOBS` is never overridden. Otherwise a positive
/// `SACE_CARGO_JOBS` wins, else a third of the cores clamped to 2..=6: several concurrent
/// validations (each a cargo with its own rustc pool) must not oversubscribe a laptop.
pub(crate) fn default_build_jobs(
    explicit: Option<&str>,
    sace_jobs: Option<&str>,
    cores: usize,
) -> Option<String> {
    if explicit.is_some_and(|v| !v.trim().is_empty()) {
        return None;
    }
    let n = sace_jobs
        .and_then(|v| v.trim().parse::<usize>().ok())
        .filter(|n| *n > 0)
        .unwrap_or_else(|| (cores / 3).clamp(2, 6));
    Some(n.to_string())
}

/// The `nice` binary used to lower the CPU priority of background builds.
pub(crate) const NICE_BIN: &str = "/usr/bin/nice";

/// Niceness for background cargo / rustc runs from `SACE_BUILD_NICE`: unset, empty or unparsable
/// means 10, `0` (or negative) disables it, larger values are capped at 19. Only `nice` is used,
/// never a `QoS` / background policy, so Apple Silicon keeps the work on performance cores.
pub(crate) fn build_niceness(raw: Option<&str>) -> Option<u8> {
    let n = raw
        .map(str::trim)
        .filter(|v| !v.is_empty())
        .and_then(|v| v.parse::<i64>().ok())
        .unwrap_or(10);
    u8::try_from(n.clamp(0, 19)).ok().filter(|n| *n > 0)
}

/// `program` run through `nice -n <niceness>` when a niceness is given and `nice_bin` exists,
/// else `program` itself. `nice` execs `program` in place (same pid, same process group, same
/// stdio), so exit codes, output and process-group kills are unchanged.
pub(crate) fn niced_command(
    program: impl AsRef<std::ffi::OsStr>,
    niceness: Option<u8>,
    nice_bin: &Path,
) -> Command {
    match niceness {
        Some(n) if cfg!(unix) && nice_bin.is_file() => {
            let mut cmd = sace_host::command(nice_bin);
            cmd.arg("-n").arg(n.to_string()).arg(program);
            cmd
        }
        _ => sace_host::command(program),
    }
}

/// A background build tool (`cargo`, replayed `rustc`) at the `SACE_BUILD_NICE` priority.
pub(crate) fn background_command(program: impl AsRef<std::ffi::OsStr>) -> Command {
    niced_command(
        program,
        build_niceness(std::env::var("SACE_BUILD_NICE").ok().as_deref()),
        Path::new(NICE_BIN),
    )
}

/// `cargo metadata --no-deps` of `manifest_dir`, cached until any manifest that decides its
/// workspace changes ([`membership_key`]).
pub(crate) fn metadata(state: &mut MetaCache, manifest_dir: &Path) -> Result<Value, String> {
    if let Some((key, v)) = state.metadata.get(manifest_dir)
        && *key == metadata_key(state, manifest_dir, v)
    {
        return Ok(v.clone());
    }
    let out = cargo_cmd()
        .args([
            "metadata",
            "--no-deps",
            "--format-version",
            "1",
            "--manifest-path",
        ])
        .arg(manifest_dir.join("Cargo.toml"))
        .current_dir(manifest_dir)
        .output()
        .map_err(|e| format!("failed to run `{} metadata`: {e}", cargo_bin()))?;
    if !out.status.success() {
        return Err(format!(
            "`cargo metadata` failed: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    let v: Value =
        serde_json::from_slice(&out.stdout).map_err(|e| format!("bad cargo metadata JSON: {e}"))?;
    let key = metadata_key(state, manifest_dir, &v);
    state
        .metadata
        .insert(manifest_dir.to_path_buf(), (key, v.clone()));
    Ok(v)
}

/// Cache key of a `cargo metadata` result: [`membership_key`] plus the content of every package
/// manifest it lists, so an edited dependency list (a new workspace edge) refreshes the package
/// graph that `-p` scoping walks.
fn metadata_key(state: &MetaCache, manifest_dir: &Path, meta: &Value) -> String {
    let ws_root = PathBuf::from(meta["workspace_root"].as_str().unwrap_or(""));
    let mut s = membership_key(state, manifest_dir, &ws_root);
    for pkg in meta["packages"].as_array().into_iter().flatten() {
        if let Some(m) = pkg["manifest_path"].as_str() {
            let h = fs::read(m).map_or_else(|_| "-".into(), |b| sha256_hex(&b));
            _ = write!(s, "\n{m}={h}");
        }
    }
    sha256_hex(s.as_bytes())
}

/// A 1-based source line as a diagnostic `u32` (saturating).
pub(crate) fn line_u32(line: usize) -> u32 {
    u32::try_from(line).unwrap_or(u32::MAX)
}

/// `s` as a TOML basic string (a JSON string literal is one: same escapes, same quotes).
/// Serializing a `&str` cannot fail.
fn toml_str(s: &str) -> String {
    serde_json::to_string(s).unwrap_or_default()
}

fn toml_list(v: &Value) -> String {
    let items: Vec<String> = v
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|x| x.as_str())
        .map(toml_str)
        .collect();
    format!("[{}]", items.join(", "))
}

fn rel_to(p: &str, base: &Path) -> String {
    Path::new(p).strip_prefix(base).map_or_else(
        |_| p.to_string(),
        |r| r.to_string_lossy().replace('\\', "/"),
    )
}

/// Extract top-level TOML `[header]` sections whose header name satisfies `pred`.
fn extract_toml_sections(text: &str, pred: impl Fn(&str) -> bool) -> Vec<(String, Vec<String>)> {
    let mut sections: Vec<(String, Vec<String>)> = Vec::new();
    let mut current: Option<(String, Vec<String>)> = None;
    for line in text.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with('[') && !trimmed.starts_with("[[") {
            if let Some(prev) = current.take() {
                sections.push(prev);
            }
            if let Some(close) = trimmed.find(']') {
                let header = trimmed[1..close].trim();
                if pred(header) {
                    current = Some((header.to_string(), Vec::new()));
                }
            }
            continue;
        }
        if let Some((_, lines)) = &mut current {
            lines.push(line.to_string());
        }
    }
    if let Some(prev) = current {
        sections.push(prev);
    }
    sections
}

/// Rewrite relative `path = "..."` / `path = '...'` assignments inside a `[patch.*]` line so
/// they resolve from a synthesized standalone mirror anywhere in temp space.
fn absolutize_patch_line(line: &str, ws_root: &Path) -> String {
    let mut out = String::with_capacity(line.len());
    let mut rest = line;
    while let Some(idx) = rest.find("path") {
        let before = &rest[..idx];
        let prev_ok = before
            .chars()
            .next_back()
            .is_none_or(|c| !(c.is_ascii_alphanumeric() || c == '_' || c == '-'));
        let after_key = &rest[idx + 4..];
        let trimmed = after_key.trim_start();
        if prev_ok && let Some(after_eq) = trimmed.strip_prefix('=') {
            let after_eq_trim = after_eq.trim_start();
            let quote = after_eq_trim.chars().next();
            if let Some(q @ ('"' | '\'')) = quote
                && let Some(val_rest) = after_eq_trim.get(1..)
                && let Some(end_q) = val_rest.find(q)
            {
                let raw_path = &val_rest[..end_q];
                let p = Path::new(raw_path);
                let resolved = if p.is_absolute() {
                    raw_path.to_string()
                } else {
                    let joined = ws_root.join(p);
                    fs::canonicalize(&joined)
                        .unwrap_or(joined)
                        .to_string_lossy()
                        .into_owned()
                };
                out.push_str(before);
                out.push_str("path = ");
                out.push_str(&toml_str(&resolved));
                rest = &val_rest[end_q + 1..];
                continue;
            }
        }
        out.push_str(&rest[..idx + 4]);
        rest = after_key;
    }
    out.push_str(rest);
    out
}

/// A standalone manifest for a package that inherits from an outer workspace
/// (`version.workspace = true`, `serde.workspace = true`, `[lints] workspace = true`,
/// `[patch.*]`, ...), built from `cargo metadata` plus workspace lints and patches.
fn synthesize_manifest(pkg: &Value, manifest_dir: &Path, ws_root: &Path) -> String {
    let s = |k: &str| pkg[k].as_str().unwrap_or("").to_string();
    let mut t = String::new();
    t.push_str("# Generated by sace-adapter-rs from `cargo metadata` (standalone copy of a workspace member).\n");
    t.push_str("[package]\n");
    _ = writeln!(
        t,
        "name = {}\nversion = {}\nedition = {}\npublish = false",
        toml_str(&s("name")),
        toml_str(&s("version")),
        toml_str(&s("edition"))
    );
    t.push_str("autobins = false\nautoexamples = false\nautotests = false\nautobenches = false\n");
    if let Some(l) = pkg["links"].as_str() {
        _ = writeln!(t, "links = {}", toml_str(l));
    }
    let targets = pkg["targets"].as_array().cloned().unwrap_or_default();
    let kinds = |tg: &Value| -> Vec<String> {
        tg["kind"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(|k| k.as_str().map(String::from))
            .collect()
    };
    match targets
        .iter()
        .find(|tg| kinds(tg).iter().any(|k| k == "custom-build"))
    {
        Some(b) => {
            _ = writeln!(
                t,
                "build = {}",
                toml_str(&rel_to(b["src_path"].as_str().unwrap_or(""), manifest_dir))
            );
        }
        None => t.push_str("build = false\n"),
    }
    for tg in &targets {
        let k = kinds(tg);
        let name = tg["name"].as_str().unwrap_or("");
        let path = rel_to(tg["src_path"].as_str().unwrap_or(""), manifest_dir);
        if k.iter().any(|k| {
            matches!(
                k.as_str(),
                "lib" | "rlib" | "dylib" | "cdylib" | "staticlib" | "proc-macro"
            )
        }) {
            _ = writeln!(
                t,
                "\n[lib]\nname = {}\npath = {}",
                toml_str(name),
                toml_str(&path)
            );
            if k.iter().any(|k| k == "proc-macro") {
                t.push_str("proc-macro = true\n");
            } else {
                _ = writeln!(t, "crate-type = {}", toml_list(&tg["crate_types"]));
            }
        } else if k.iter().any(|k| k == "bin") {
            _ = writeln!(
                t,
                "\n[[bin]]\nname = {}\npath = {}",
                toml_str(name),
                toml_str(&path)
            );
        } else if k.iter().any(|k| k == "test") {
            _ = writeln!(
                t,
                "\n[[test]]\nname = {}\npath = {}",
                toml_str(name),
                toml_str(&path)
            );
        } else if k.iter().any(|k| k == "example") {
            _ = writeln!(
                t,
                "\n[[example]]\nname = {}\npath = {}",
                toml_str(name),
                toml_str(&path)
            );
        }
    }
    if let Some(feats) = pkg["features"].as_object()
        && !feats.is_empty()
    {
        t.push_str("\n[features]\n");
        for (k, v) in feats {
            _ = writeln!(t, "{} = {}", toml_str(k), toml_list(v));
        }
    }
    let mut sections: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for d in pkg["dependencies"].as_array().into_iter().flatten() {
        let sec = match d["kind"].as_str() {
            Some("dev") => "dev-dependencies",
            Some("build") => "build-dependencies",
            _ => "dependencies",
        };
        let sec = match d["target"].as_str() {
            Some(tg) => format!("target.{}.{sec}", toml_str(tg)),
            None => sec.to_string(),
        };
        let name = d["name"].as_str().unwrap_or("");
        let key = d["rename"].as_str().unwrap_or(name);
        let mut fields = Vec::new();
        if d["rename"].is_string() {
            fields.push(format!("package = {}", toml_str(name)));
        }
        if let Some(p) = d["path"].as_str() {
            fields.push(format!("path = {}", toml_str(p)));
        }
        let source = d["source"].as_str().unwrap_or("");
        if let Some(git) = source.strip_prefix("git+") {
            let (url, frag) = git
                .split_once('#')
                .map_or((git, None), |(u, f)| (u, Some(f)));
            let url = url.split('?').next().unwrap_or(url);
            fields.push(format!("git = {}", toml_str(url)));
            if let Some(rev) = frag {
                fields.push(format!("rev = {}", toml_str(rev)));
            }
        }
        if let Some(req) = d["req"].as_str()
            && req != "*"
        {
            fields.push(format!("version = {}", toml_str(req)));
        }
        if let Some(r) = d["registry"].as_str() {
            fields.push(format!("registry = {}", toml_str(r)));
        }
        let feats = &d["features"];
        if feats.as_array().is_some_and(|a| !a.is_empty()) {
            fields.push(format!("features = {}", toml_list(feats)));
        }
        if d["uses_default_features"] == Value::Bool(false) {
            fields.push("default-features = false".into());
        }
        if d["optional"] == Value::Bool(true) {
            fields.push("optional = true".into());
        }
        sections.entry(sec).or_default().push(format!(
            "{} = {{ {} }}",
            toml_str(key),
            fields.join(", ")
        ));
    }
    for (sec, lines) in sections {
        _ = writeln!(t, "\n[{sec}]\n{}", lines.join("\n"));
    }
    let member_toml = fs::read_to_string(manifest_dir.join("Cargo.toml")).unwrap_or_default();
    let ws_toml = fs::read_to_string(ws_root.join("Cargo.toml")).unwrap_or_default();
    let member_lints =
        extract_toml_sections(&member_toml, |h| h == "lints" || h.starts_with("lints."));
    let inherits_ws_lints = member_lints.iter().any(|(h, lines)| {
        h == "lints"
            && lines.iter().any(|line| {
                let code = line.split('#').next().unwrap_or("").trim();
                code.split_once('=')
                    .is_some_and(|(k, v)| k.trim() == "workspace" && v.trim() == "true")
            })
    });
    if inherits_ws_lints {
        for (header, lines) in extract_toml_sections(&ws_toml, |h| {
            h == "workspace.lints" || h.starts_with("workspace.lints.")
        }) {
            let renamed = header.strip_prefix("workspace.").unwrap_or(&header);
            _ = writeln!(t, "\n[{renamed}]\n{}", lines.join("\n"));
        }
    } else {
        for (header, lines) in member_lints {
            _ = writeln!(t, "\n[{header}]\n{}", lines.join("\n"));
        }
    }
    for (header, lines) in extract_toml_sections(&ws_toml, |h| {
        h.starts_with("patch.") || h.starts_with("\"patch\".") || h.starts_with("'patch'.")
    }) {
        let rewritten: Vec<String> = lines
            .iter()
            .map(|line| absolutize_patch_line(line, ws_root))
            .collect();
        _ = writeln!(t, "\n[{header}]\n{}", rewritten.join("\n"));
    }
    t.push_str("\n# Standalone: never join an enclosing workspace.\n[workspace]\n");
    t
}

/// Filesystem walk of `root` (no git): skips `.git`, `node_modules`, dot-dirs other than `.cargo`,
/// and `target/` directories that are Cargo build output — but NOT a source module directory that
/// happens to be named `target` (`src/input/target/mod.rs`).
fn walk_tree(root: &Path, out: &mut Vec<String>) {
    let mut stack = vec![root.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let Ok(rd) = fs::read_dir(&dir) else { continue };
        for ent in rd.flatten() {
            let name = ent.file_name().to_string_lossy().to_string();
            let Ok(ft) = ent.file_type() else { continue };
            let p = ent.path();
            if ft.is_dir() {
                if name == "node_modules"
                    || name == ".git"
                    || (name.starts_with('.') && name != ".cargo")
                    || (name == "target" && import::is_build_output_dir(&p))
                {
                    continue;
                }
                stack.push(p);
            } else if ft.is_file()
                && let Ok(rel) = p.strip_prefix(root)
            {
                out.push(rel.to_string_lossy().replace('\\', "/"));
            }
        }
    }
    out.sort();
}

/// The base files of `dir` to mirror. Inside a git worktree: every tracked file (git already
/// applied `.gitignore`, including `!…/target/…` re-includes; deleted files are skipped and
/// submodules walked), every untracked-but-not-ignored file outside build / vendor dirs, plus
/// the Cargo inputs that are often ignored (`Cargo.lock`, `rust-toolchain*`, `.cargo/**`), plus
/// small gitignored build inputs ([`ignored_base_files`]). Otherwise a filesystem walk
/// ([`walk_tree`]).
fn mirror_base_files(dir: &Path) -> Vec<String> {
    let Some(git) = import::git_files(dir) else {
        let mut out = Vec::new();
        walk_tree(dir, &mut out);
        return out;
    };
    let mut out: BTreeSet<String> = BTreeSet::new();
    for rel in &git.tracked {
        match fs::symlink_metadata(dir.join(rel)) {
            Ok(m) if m.is_file() => {
                out.insert(rel.clone());
            }
            Ok(m) if m.is_dir() => {
                let mut sub = Vec::new();
                walk_tree(&dir.join(rel), &mut sub);
                out.extend(sub.into_iter().map(|r| format!("{rel}/{r}")));
            }
            _ => {}
        }
    }
    for rel in &git.untracked {
        if !import::untracked_in_skipped_dir(dir, rel)
            && fs::symlink_metadata(dir.join(rel)).is_ok_and(|m| m.is_file())
        {
            out.insert(rel.clone());
        }
    }
    for f in ["Cargo.lock", "rust-toolchain", "rust-toolchain.toml"] {
        if dir.join(f).is_file() {
            out.insert(f.to_string());
        }
    }
    out.extend(ignored_base_files(dir));
    let mut cargo_cfg = Vec::new();
    walk_tree(&dir.join(".cargo"), &mut cargo_cfg);
    out.extend(cargo_cfg.into_iter().map(|r| format!(".cargo/{r}")));
    out.into_iter().collect()
}

/// Write `bytes` to `path` only when they differ, so an unchanged mirror file keeps its mtime
/// (and cargo its warm fingerprint); a changed one always advances its mtime (#284).
fn write_if_changed(path: &Path, bytes: &[u8]) -> Result<bool, String> {
    if fs::read(path).ok().as_deref() == Some(bytes) {
        return Ok(false);
    }
    let previous = fs::metadata(path).and_then(|meta| meta.modified()).ok();
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).map_err(|e| format!("mkdir {}: {e}", parent.display()))?;
    }
    fs::write(path, bytes).map_err(|e| format!("write {}: {e}", path.display()))?;
    ensure_mtime_advanced(path, previous);
    Ok(true)
}

/// Copy one base file into the mirror: bytes only when they differ (cargo fingerprints stay
/// warm), and ALWAYS the permission bits, so an executable (a repo-local `linker = "scripts/…"`
/// wrapper, a build helper) stays executable — including a stale `0644` copy left in a
/// persistent scratch dir by an older adapter whose bytes already match.
fn mirror_file(src: &Path, dst: &Path) -> Result<bool, String> {
    let bytes = fs::read(src).map_err(|e| format!("read {}: {e}", src.display()))?;
    let changed = write_if_changed(dst, &bytes)?;
    sync_permissions(src, dst)?;
    Ok(changed)
}

#[cfg(unix)]
fn sync_permissions(src: &Path, dst: &Path) -> Result<(), String> {
    use std::os::unix::fs::PermissionsExt;
    let mode = |p: &Path| {
        fs::metadata(p)
            .map(|m| m.permissions().mode() & 0o7777)
            .map_err(|e| format!("stat {}: {e}", p.display()))
    };
    // Owner-writable always: the mirror rewrites overlay files in place.
    let want = mode(src)? | 0o200;
    if mode(dst)? != want {
        fs::set_permissions(dst, fs::Permissions::from_mode(want))
            .map_err(|e| format!("chmod {}: {e}", dst.display()))?;
    }
    Ok(())
}

#[cfg(not(unix))]
fn sync_permissions(_src: &Path, _dst: &Path) -> Result<(), String> {
    Ok(())
}

fn configured_dir(explicit: Option<&Path>, var: &str, default_leaf: &str) -> PathBuf {
    let dir = explicit.map_or_else(
        || {
            std::env::var(var).map_or_else(
                |_| {
                    std::env::temp_dir()
                        .join("sace-adapter-rs")
                        .join(default_leaf)
                },
                PathBuf::from,
            )
        },
        Path::to_path_buf,
    );
    // Cargo runs with the mirror as its cwd. Resolve relative overrides in the adapter so
    // Cargo and the target lock use the same directory.
    std::path::absolute(&dir).unwrap_or(dir)
}

struct Mirror {
    scratch: PathBuf,
    paths: PathMap,
    workspace_mode: bool,
    /// `-p` selection of a workspace-mode check (`None`: `--workspace`), see
    /// [`PackageScope::for_check`].
    scope: Option<PackageScope>,
    /// Repo-layout root when a nested workspace reaches path packages outside itself (#92): the
    /// mirror is then `<layout>/<sub_prefix>` and those packages sit at their repo-relative
    /// paths under `layout`, so `../../crates/x` resolves inside the scratch dir.
    layout: Option<PathBuf>,
    /// Repo-relative dirs of the external path packages mirrored under `layout`.
    external: BTreeSet<String>,
}

impl Mirror {
    /// Whether the snapshot path lies in an external path package mirrored beside a nested
    /// workspace ([`Mirror::layout`]).
    fn is_external(&self, path_meta: &str) -> bool {
        let workspace_path = self.paths.to_mirror(path_meta).is_some();
        self.external.iter().any(|directory| {
            if directory.is_empty() {
                return !workspace_path;
            }
            let ancestor = self
                .paths
                .sub_prefix
                .strip_prefix(directory)
                .is_some_and(|tail| tail.starts_with('/'));
            (!workspace_path || !ancestor)
                && path_meta
                    .strip_prefix(directory)
                    .is_some_and(|tail| tail.starts_with('/'))
        })
    }

    /// Whether the snapshot changes a file of an external path package relative to `root` on
    /// disk (a projection whose text differs, or a whole-file delete).
    fn external_edited(
        &self,
        root: &Path,
        projections: &BTreeMap<String, Projection>,
        deleted: &BTreeSet<String>,
    ) -> bool {
        deleted.iter().any(|p| self.is_external(p))
            || projections.iter().any(|(p, pr)| {
                self.is_external(p)
                    && fs::read_to_string(root.join(p)).ok().as_deref() != Some(pr.text.as_str())
            })
    }

    /// The directory every local source of the check lives under: the repo layout of a nested
    /// workspace with external path packages, else the mirror itself.
    fn local_root(&self) -> &Path {
        self.layout.as_deref().unwrap_or(&self.scratch)
    }

    /// Snapshot path of a file rustc reported (relative to the mirror, or absolute; a file of an
    /// external path package maps to its repo-relative path).
    fn snapshot_path(&self, file: &str) -> String {
        let file = compiler_path(file);
        if !compiler_path_is_absolute(&file) {
            return normalize_rel(&self.paths.to_snapshot(&file));
        }
        if let Some(layout) = &self.layout
            && let Some(rel) = compiler_relative_to(&file, layout)
        {
            return rel.to_owned();
        }
        self.paths
            .to_snapshot(compiler_relative_to(&file, &self.scratch).unwrap_or(&file))
    }
}

/// One workspace member from `cargo metadata`: its name, its directory relative to the workspace
/// root (`""` for a root package), the workspace members it depends on (any kind), whether it
/// builds a `proc-macro` target, and the workspace-relative paths of any `custom-build` targets.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Member {
    name: String,
    dir: String,
    deps: BTreeSet<String>,
    is_proc_macro: bool,
    build_scripts: BTreeSet<String>,
}

/// The `-p` selection of one workspace check.
#[derive(Debug, Clone, PartialEq, Eq)]
struct PackageScope {
    /// Selected package names, sorted.
    selected: Vec<String>,
    /// Every workspace member as (directory relative to the workspace root, name).
    members: Vec<(String, String)>,
}

impl PackageScope {
    /// Whether the workspace-relative `rel` belongs to a selected package.
    fn selects(&self, rel: &str) -> bool {
        Self::owner_of(&self.members, rel).is_some_and(|o| self.selected.iter().any(|s| s == o))
    }

    /// The member owning a workspace-relative path: the longest member directory containing it.
    fn owner_of<'a>(members: &'a [(String, String)], rel: &str) -> Option<&'a str> {
        members
            .iter()
            .filter(|(dir, _)| dir.is_empty() || rel == dir || rel.starts_with(&format!("{dir}/")))
            .max_by_key(|(dir, _)| dir.len())
            .map(|(_, name)| name.as_str())
    }

    /// Build configuration whose change can alter every package (manifests, the lockfile, cargo
    /// config, the toolchain pin): touching one disables `-p` scoping.
    fn is_build_config(rel: &str) -> bool {
        let file = rel.rsplit('/').next().unwrap_or(rel);
        matches!(
            file,
            "Cargo.toml" | "Cargo.lock" | "rust-toolchain" | "rust-toolchain.toml"
        ) || rel.starts_with(".cargo/")
            || rel.contains("/.cargo/")
    }

    /// The workspace members of `meta` with their workspace dependency edges (matched by
    /// canonical `path`, so a renamed dependency still counts). `None` when a member lies outside
    /// `ws_root` or the metadata is malformed (the caller then checks the whole workspace).
    fn workspace_members(meta: &Value, ws_root: &Path) -> Option<Vec<Member>> {
        let canon = |p: &Path| fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf());
        let ws_root = canon(ws_root);
        let ids: BTreeSet<&str> = meta["workspace_members"]
            .as_array()?
            .iter()
            .filter_map(Value::as_str)
            .collect();
        let pkgs: Vec<&Value> = meta["packages"]
            .as_array()?
            .iter()
            .filter(|p| p["id"].as_str().is_some_and(|id| ids.contains(id)))
            .collect();
        let mut dirs: Vec<(PathBuf, String)> = Vec::with_capacity(pkgs.len());
        for p in &pkgs {
            let dir = canon(Path::new(p["manifest_path"].as_str()?).parent()?);
            dirs.push((dir, p["name"].as_str()?.to_string()));
        }
        let mut out = Vec::with_capacity(pkgs.len());
        for (p, (dir, name)) in pkgs.iter().zip(&dirs) {
            let rel = dir
                .strip_prefix(&ws_root)
                .ok()?
                .to_string_lossy()
                .replace('\\', "/");
            let deps = p["dependencies"]
                .as_array()
                .into_iter()
                .flatten()
                .filter_map(|d| d["path"].as_str())
                .filter_map(|dp| {
                    let dp = canon(Path::new(dp));
                    dirs.iter().find(|(d, _)| *d == dp).map(|(_, n)| n.clone())
                })
                .filter(|n| n != name)
                .collect();
            let mut is_proc_macro = false;
            let mut build_scripts = BTreeSet::new();
            for target in p["targets"].as_array().into_iter().flatten() {
                let kinds = target["kind"].as_array().into_iter().flatten();
                for kind in kinds.filter_map(Value::as_str) {
                    if kind == "proc-macro" {
                        is_proc_macro = true;
                    }
                    if kind == "custom-build"
                        && let Some(src_path) = target["src_path"].as_str()
                    {
                        let src_path = canon(Path::new(src_path));
                        if let Ok(rel_src) = src_path.strip_prefix(&ws_root) {
                            build_scripts.insert(rel_src.to_string_lossy().replace('\\', "/"));
                        }
                    }
                }
            }
            out.push(Member {
                name: name.clone(),
                dir: rel,
                deps,
                is_proc_macro,
                build_scripts,
            });
        }
        Some(out)
    }

    /// Whether `rel` is a build script or a non-`src/` Rust helper inside a member that has a
    /// `custom-build` target.
    fn is_build_script_file(member: &Member, rel: &str) -> bool {
        if rel == "build.rs" || rel.ends_with("/build.rs") || member.build_scripts.contains(rel) {
            return true;
        }
        if member.build_scripts.is_empty() {
            return false;
        }
        let in_src = if member.dir.is_empty() {
            rel.starts_with("src/")
        } else {
            rel.starts_with(&format!("{}/src/", member.dir))
        };
        !in_src
    }

    /// Select the owners of all touched files, expanding through reverse dependencies unless
    /// the caller has certified that every changed crate's contract is unchanged and no touched
    /// member is a proc-macro crate or build script. Unknown ownership or build configuration
    /// requires a workspace check.
    fn affected(
        members: &[(String, String)],
        graph: &[Member],
        touched: &BTreeSet<String>,
        direct_only: bool,
    ) -> Option<BTreeSet<String>> {
        if touched.is_empty() || touched.iter().any(|t| Self::is_build_config(t)) {
            return None;
        }
        let mut out: BTreeSet<String> = BTreeSet::new();
        let mut safe_direct = direct_only;
        for rel in touched {
            let owner = Self::owner_of(members, rel)?;
            if let Some(member) = graph.iter().find(|m| m.name == owner)
                && (member.is_proc_macro || Self::is_build_script_file(member, rel))
            {
                safe_direct = false;
            }
            out.insert(owner.to_owned());
        }
        if safe_direct {
            return Some(out);
        }
        let mut frontier: Vec<String> = out.iter().cloned().collect();
        while let Some(pkg) = frontier.pop() {
            for m in graph {
                if m.deps.contains(&pkg) && out.insert(m.name.clone()) {
                    frontier.push(m.name.clone());
                }
            }
        }
        Some(out)
    }

    /// Narrow a workspace-mode check to the affected packages (`cargo check -p …`), or `None` for
    /// `--workspace`: not a workspace mirror, `SACE_RS_SCOPE=0`, the call's touched files are
    /// unknown or include build configuration, a touched file maps to no member, or every member
    /// is affected.
    fn for_check(state: &mut CheckState, ctx: &Ctx<'_>, mirror: &Mirror) -> Option<PackageScope> {
        if !mirror.workspace_mode || std::env::var("SACE_RS_SCOPE").is_ok_and(|v| v.trim() == "0") {
            return None;
        }
        // An edited external path package can break any member that depends on it.
        let source_root = state
            .snapshot_mirrors
            .get(&ctx.root)
            .map_or(ctx.root.as_path(), |m| m.source_root.as_path());
        if mirror.external_edited(source_root, ctx.projections, ctx.deleted) {
            return None;
        }
        let rel: BTreeSet<String> = ctx
            .touched?
            .iter()
            .map(|p| mirror.paths.to_mirror(p))
            .collect::<Option<_>>()?;
        let meta = metadata(&mut state.meta, &ctx.manifest_dir).ok()?;
        let graph = Self::workspace_members(&meta, &ctx.manifest_dir)?;
        let members: Vec<_> = graph
            .iter()
            .map(|m| (m.dir.clone(), m.name.clone()))
            .collect();
        // Non-`.rs` compile-time inputs (e.g. `include!`/`include_str!`/`include_bytes!` assets)
        // in the mirror can alter macro/const/item expansion in downstream crates, so fail closed
        // to reverse-impact scoping whenever any non-build-config non-`.rs` projection is present.
        let has_non_rust_input = ctx
            .projections
            .keys()
            .any(|p| !import::is_rs_path(p) && !Self::is_build_config(p));
        let direct_only =
            ctx.hints.direct_packages_only && ctx.deleted.is_empty() && !has_non_rust_input;
        let selected = Self::affected(&members, &graph, &rel, direct_only)?;
        if selected.len() >= members.len() {
            return None;
        }
        Some(PackageScope {
            selected: selected.into_iter().collect(),
            members,
        })
    }
}

/// Maps snapshot paths (`path_meta`, relative to the import `root`) to paths inside the mirror
/// (relative to `manifest_dir`) and back. Either side may contain the other: an import of a
/// member crate (`root` below `manifest_dir`, `root_prefix = "crates/a"`) or a nested standalone
/// workspace below the import root (`manifest_dir` below `root`, `sub_prefix = "tools/x"`).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct PathMap {
    /// `root` relative to `manifest_dir` (`""` unless `root` is below it).
    root_prefix: String,
    /// `manifest_dir` relative to `root` (`""` unless `manifest_dir` is below it).
    sub_prefix: String,
}

impl PathMap {
    fn new(root: &Path, manifest_dir: &Path) -> Self {
        let rel = |a: &Path, b: &Path| {
            a.strip_prefix(b)
                .map(|r| r.to_string_lossy().replace('\\', "/"))
                .unwrap_or_default()
        };
        PathMap {
            root_prefix: rel(root, manifest_dir),
            sub_prefix: rel(manifest_dir, root),
        }
    }

    /// Mirror path of a snapshot file, or `None` when the file is outside `manifest_dir`.
    fn to_mirror(&self, path_meta: &str) -> Option<String> {
        let path_meta = compiler_path(path_meta);
        if self.sub_prefix.is_empty() {
            Some(join_prefix(&self.root_prefix, &path_meta))
        } else {
            path_meta
                .strip_prefix(&format!("{}/", self.sub_prefix))
                .map(String::from)
        }
    }

    /// Snapshot path of a mirror-relative file (absolute paths are returned unchanged).
    fn to_snapshot(&self, rel: &str) -> String {
        let rel = compiler_path(rel);
        if compiler_path_is_absolute(&rel) {
            return rel;
        }
        if !self.sub_prefix.is_empty() {
            return join_prefix(&self.sub_prefix, &rel);
        }
        rel.strip_prefix(&format!("{}/", self.root_prefix))
            .map_or(rel.clone(), String::from)
    }
}

/// Mirror the requested workspace and overlay its snapshot, retaining the import's directory
/// layout for nested workspaces. Cargo can then resolve sibling path dependencies and local
/// patch sources, including transitive packages whose own manifests inherit from another root.
fn sync_mirror(
    state: &mut CheckState,
    root: &Path,
    manifest_dir: &Path,
    projections: &BTreeMap<String, Projection>,
    deleted: &BTreeSet<String>,
    leaf: &str,
) -> Result<Mirror, String> {
    let meta = metadata(&mut state.meta, manifest_dir)?;
    let ws_root = PathBuf::from(meta["workspace_root"].as_str().unwrap_or(""));
    let ws_root = fs::canonicalize(&ws_root).unwrap_or(ws_root);
    let workspace_mode = ws_root == manifest_dir;
    let paths = PathMap::new(root, manifest_dir);
    if state.snapshot_mirrors.contains_key(root) {
        let mut external = if paths.sub_prefix.is_empty() {
            BTreeSet::new()
        } else {
            external_path_packages(state, root, manifest_dir, &meta)?
        };
        if let Some(files) = state.snapshot_mirrors.get(root) {
            external.extend(possible_dependency_packages(
                root,
                root,
                manifest_dir,
                &meta,
                files
                    .overlays
                    .iter()
                    .filter(|(_, hash)| hash.is_some())
                    .map(|(path, _)| path.as_str()),
            ));
        }
        return Ok(Mirror {
            scratch: manifest_dir.to_path_buf(),
            paths,
            workspace_mode,
            scope: None,
            layout: Some(root.to_path_buf()),
            external,
        });
    }
    let nested_workspace = workspace_mode && !paths.sub_prefix.is_empty();
    let mut external = if nested_workspace {
        external_path_packages(state, root, manifest_dir, &meta)?
    } else {
        BTreeSet::new()
    };
    let manifest_text = if workspace_mode {
        fs::read_to_string(manifest_dir.join("Cargo.toml"))
            .map_err(|e| format!("read Cargo.toml: {e}"))?
    } else {
        let want = manifest_dir.join("Cargo.toml");
        let pkg = meta["packages"]
            .as_array()
            .into_iter()
            .flatten()
            .find(|p| {
                p["manifest_path"]
                    .as_str()
                    .map(|m| fs::canonicalize(m).unwrap_or_else(|_| PathBuf::from(m)))
                    == Some(want.clone())
            })
            .ok_or_else(|| format!("package for {} not found in cargo metadata", want.display()))?;
        synthesize_manifest(pkg, manifest_dir, &ws_root)
    };
    // Cargo's no-deps metadata omits patch sources, which can also live outside the workspace.
    let repo_layout = nested_workspace
        && (!external.is_empty()
            || manifest_text.lines().any(|line| {
                line.trim_start().strip_prefix('[').is_some_and(|table| {
                    ["patch", "\"patch\"", "'patch'"].iter().any(|key| {
                        table
                            .trim_start()
                            .strip_prefix(key)
                            .is_some_and(|rest| rest.trim_start().starts_with(['.', ']']))
                    })
                })
            }));
    let key = manifest_cache_key(manifest_dir);
    let explicit_scratch = state.explicit_scratch();
    let scratch_parent = if explicit_scratch {
        state.scratch_root().join(&key)
    } else {
        // Concurrent adapter processes must use isolated projected sources.
        state
            .scratch_root()
            .join(format!("{key}-p{}", std::process::id()))
    };
    let layout = repo_layout.then(|| {
        let root_key = manifest_cache_key(root);
        scratch_parent.join(format!("{leaf}-repo-{root_key}"))
    });
    let scratch = match &layout {
        Some(layout) => layout.join(&paths.sub_prefix),
        None => scratch_parent.join(leaf),
    };
    fs::create_dir_all(&scratch).map_err(|e| format!("mkdir {}: {e}", scratch.display()))?;
    let scratch_parent = fs::canonicalize(&scratch_parent).unwrap_or(scratch_parent);
    if !explicit_scratch {
        state.owned_scratches.insert(scratch_parent.clone());
    }
    let scratch = fs::canonicalize(&scratch).unwrap_or(scratch);
    let layout = layout.map(|layout| fs::canonicalize(&layout).unwrap_or(layout));
    let mirror_root = layout.as_deref().unwrap_or(&scratch);
    let source = if repo_layout { root } else { manifest_dir };
    // A repo-layout mirror already contains the workspace's ancestor Cargo config.
    sync_ancestor_config(&scratch_parent, root, source)?;
    let source_paths = PathMap::new(root, source);

    let mut overlay: BTreeMap<String, Vec<u8>> = projections
        .iter()
        .filter_map(|(path, projection)| {
            let relative = source_paths.to_mirror(path)?;
            Some((relative, projection.text.clone().into_bytes()))
        })
        .collect();
    let gone: BTreeSet<String> = deleted
        .iter()
        .filter_map(|path| source_paths.to_mirror(path))
        .filter(|path| !overlay.contains_key(path))
        .collect();
    let manifest_rel = if repo_layout {
        join_prefix(&paths.sub_prefix, "Cargo.toml")
    } else {
        "Cargo.toml".to_string()
    };
    overlay.insert(manifest_rel, manifest_text.into_bytes());
    if !workspace_mode && let Ok(lock) = fs::read(ws_root.join("Cargo.lock")) {
        overlay.insert("Cargo.lock".into(), lock);
    }

    sync_base_tree(state, source, manifest_dir, mirror_root, &overlay, &gone)?;
    if let Some(manifests) = state.mirrored_manifests.get(mirror_root) {
        external.extend(possible_dependency_packages(
            root,
            source,
            manifest_dir,
            &meta,
            manifests.iter().map(String::as_str),
        ));
    }
    for (rel, bytes) in &overlay {
        if rel == "Cargo.lock" && !workspace_mode {
            let src = sha256_hex(bytes);
            let dst = mirror_root.join(rel);
            if state.lock_source.get(&scratch) == Some(&src) && dst.is_file() {
                continue;
            }
            write_if_changed(&dst, bytes)?;
            state.lock_source.insert(scratch.clone(), src);
            continue;
        }
        write_if_changed(&mirror_root.join(rel), bytes)?;
    }
    for rel in &gone {
        let _ = fs::remove_file(mirror_root.join(rel));
    }
    state.last_overlay.insert(
        mirror_root.to_path_buf(),
        overlay.keys().chain(&gone).cloned().collect(),
    );
    Ok(Mirror {
        scratch,
        paths,
        workspace_mode,
        scope: None,
        layout,
        external,
    })
}

/// Repo-relative dirs of every local (`path`) package the nested workspace at `manifest_dir`
/// reaches outside itself, transitively (#92). A workspace mirror copies its manifests verbatim,
/// so a relative path such as `../../../../crates/x` must find `crates/x` at the same relative
/// spot inside the scratch dir. The closure walks `cargo metadata --no-deps` of each package
/// (one call answers its whole workspace). A relative dependency that climbs above the import
/// root cannot be mirrored. An absolute dependency outside the repo is read in place.
fn external_path_packages(
    state: &mut CheckState,
    root: &Path,
    manifest_dir: &Path,
    meta: &Value,
) -> Result<BTreeSet<String>, String> {
    let canon = |p: &Path| fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf());
    let root = canon(root);
    let manifest_dir = canon(manifest_dir);
    let mut index: BTreeMap<PathBuf, (PathBuf, Vec<PathBuf>)> = BTreeMap::new();
    index_path_packages(meta, &mut index);
    let mut frontier: Vec<(PathBuf, PathBuf)> = index
        .values()
        .flat_map(|(manifest, deps)| deps.iter().map(|d| (d.clone(), manifest.clone())))
        .collect();
    let mut seen: BTreeSet<PathBuf> = BTreeSet::new();
    let mut out = BTreeSet::new();
    while let Some((dep, declared_in)) = frontier.pop() {
        let dir = canon(&dep);
        if !seen.insert(dir.clone()) {
            continue;
        }
        if !dir.starts_with(&manifest_dir) {
            let Ok(rel) = dir.strip_prefix(&root) else {
                let text = fs::read_to_string(&declared_in).unwrap_or_default();
                if text.contains(&*dep.to_string_lossy()) || text.contains(&*dir.to_string_lossy())
                {
                    continue; // absolute path: resolves from the mirror too
                }
                return Err(format!(
                    "path dependency {} (declared in {}) resolves outside the repo root {}: a relative path that climbs above the import root cannot be mirrored",
                    dir.display(),
                    declared_in.display(),
                    root.display()
                ));
            };
            out.insert(rel.to_string_lossy().replace('\\', "/"));
        }
        if !index.contains_key(&dir) {
            let m = metadata(&mut state.meta, &dir)?;
            index_path_packages(&m, &mut index);
        }
        let Some((manifest, deps)) = index.get(&dir) else {
            return Err(format!(
                "path dependency {} (declared in {}) is not a package `cargo metadata` lists",
                dir.display(),
                declared_in.display()
            ));
        };
        frontier.extend(deps.iter().map(|d| (d.clone(), manifest.clone())));
    }
    Ok(out)
}

/// Index the `path` dependencies (as `cargo metadata` resolved them, workspace inheritance
/// included) of every package `meta` lists: canonical package dir -> (its manifest, dep dirs).
fn index_path_packages(meta: &Value, index: &mut BTreeMap<PathBuf, (PathBuf, Vec<PathBuf>)>) {
    for p in meta["packages"].as_array().into_iter().flatten() {
        let Some(manifest) = p["manifest_path"].as_str().map(PathBuf::from) else {
            continue;
        };
        let Some(dir) = manifest.parent() else {
            continue;
        };
        let dir = fs::canonicalize(dir).unwrap_or_else(|_| dir.to_path_buf());
        let deps = p["dependencies"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(|d| d["path"].as_str())
            .map(PathBuf::from)
            .collect();
        index.entry(dir).or_insert((manifest, deps));
    }
}

fn span_location(span: &Value) -> (String, u32) {
    (
        span["file_name"].as_str().unwrap_or("").to_string(),
        span["line_start"]
            .as_u64()
            .map_or(1, |line| u32::try_from(line).unwrap_or(u32::MAX)),
    )
}

/// Walk macro expansions outward until the span lands in a file of this crate.
fn in_crate_span<'a>(span: &'a Value, scratch: &Path) -> &'a Value {
    let mut cur = span;
    for _ in 0..16 {
        let f = compiler_path(cur["file_name"].as_str().unwrap_or(""));
        let local = !f.starts_with('<')
            && (!compiler_path_is_absolute(&f) || compiler_relative_to(&f, scratch).is_some());
        if local {
            return cur;
        }
        match cur.get("expansion").and_then(|e| e.get("span")) {
            Some(s) if s.is_object() => cur = s,
            _ => return span,
        }
    }
    cur
}

fn rustc_to_diag(
    msg: &Value,
    mirror: &Mirror,
    projections: &BTreeMap<String, Projection>,
    ctr_of_path: &BTreeMap<String, String>,
) -> Option<Diagnostic> {
    let level = msg["level"].as_str().unwrap_or("");
    if !level.starts_with("error") {
        return None;
    }
    let text = msg["message"].as_str().unwrap_or("").to_string();
    let spans = msg["spans"].as_array().cloned().unwrap_or_default();
    if spans.is_empty() && text.starts_with("aborting due to") {
        return None;
    }
    let code = msg["code"]["code"].as_str();
    let head = match code {
        Some(c) => format!("error[{c}]: {text}"),
        None => format!("error: {text}"),
    };
    let suggestion = msg["children"]
        .as_array()
        .into_iter()
        .flatten()
        .find_map(|c| {
            if c["level"].as_str() != Some("help") {
                return None;
            }
            let m = c["message"].as_str().unwrap_or("").to_string();
            let repl = c["spans"]
                .as_array()
                .and_then(|s| s.first())
                .and_then(|s| s["suggested_replacement"].as_str());
            Some(match repl {
                Some(r) => format!("{m}: `{r}`"),
                None => m,
            })
        });
    let Some(primary) = spans
        .iter()
        .find(|s| s["is_primary"].as_bool() == Some(true))
        .or(spans.first())
    else {
        return Some(diag(CRATE_SYM, 1, head, suggestion));
    };
    let span = in_crate_span(primary, mirror.local_root());
    let (file, line) = span_location(span);
    let label = span["label"].as_str().filter(|l| !l.is_empty());
    let rel = mirror.snapshot_path(&file);
    let message = match label {
        Some(l) => format!("{head} — {l} (rustc, {rel}:{line})"),
        None => format!("{head} (rustc, {rel}:{line})"),
    };
    match (projections.get(&rel), ctr_of_path.get(&rel)) {
        (Some(p), Some(cid)) => {
            let byte = span["byte_start"]
                .as_u64()
                .and_then(|n| usize::try_from(n).ok());
            let (sid, l) = byte.filter(|&n| n < p.text.len()).map_or_else(
                || locate(p, cid, line),
                |n| crate::project::locate_byte(p, cid, line, n),
            );
            Some(diag(&sid, l, message, suggestion))
        }
        _ => Some(diag(CRATE_SYM, line, message, suggestion)),
    }
}

fn adapter_diag(message: String) -> Diagnostic {
    diag(ADAPTER_SYM, 1, message, None)
}

fn millis_since(t: Instant) -> u128 {
    t.elapsed().as_millis()
}

/// Everything the backends share for one `validate_scoped` call.
struct Ctx<'a> {
    root: PathBuf,
    manifest_dir: PathBuf,
    scratch_parent: PathBuf,
    /// `CARGO_TARGET_DIR` for this original manifest (see `target_dir_for`).
    target_dir: PathBuf,
    projections: &'a BTreeMap<String, Projection>,
    ctr_of_path: &'a BTreeMap<String, String>,
    /// Snapshot paths of containers deleted by this change (removed from the mirror).
    deleted: &'a BTreeSet<String>,
    all_targets: bool,
    /// Snapshot paths of every file this group's `to_check` symbols live in (deleted ones
    /// included), or `None` when some changed file is unknown or is build configuration: only
    /// then may a workspace check be narrowed to the affected packages ([`PackageScope::for_check`]).
    touched: Option<&'a BTreeSet<String>>,
    hints: ValidateHints,
}

fn join_prefix(prefix: &str, p: &str) -> String {
    if prefix.is_empty() {
        p.to_string()
    } else {
        format!("{prefix}/{p}")
    }
}

/// Outcome of one `cargo check` run on the mirror.
struct CargoRun {
    diags: Vec<Diagnostic>,
    success: bool,
    stdout: String,
}

/// One target dir per ORIGINAL manifest. Cargo's unit hash for a path package is relative to its
/// workspace root, so two mirrors of the same package (or two checkouts of one project) would
/// otherwise share `lib<name>-<hash>.rmeta` and mtime freshness could replay one mirror's verdict
/// for the other — a false accept. Mirrors of the same manifest share the dir under
/// `.sace-target.lock` and the last-builder marker (`prepare_shared_target`).
fn target_dir_for(state: &CheckState, manifest_dir: &Path) -> PathBuf {
    state.target_root().join(manifest_cache_key(manifest_dir))
}

fn manifest_cache_key(path: &Path) -> String {
    sha256_hex(cache_path_key(path).as_bytes())[..16].to_owned()
}

/// The one spelling of `path` for cache keys and the last-mirror marker (#284): canonicalized
/// when it exists (drive aliases, junctions, symlinks), THEN normalized, so a Windows verbatim
/// `\\?\C:\x` and an ordinary `C:/x` / `c:\x` spelling of one directory share a key.
fn cache_path_key(path: &Path) -> String {
    fs::canonicalize(path).map_or_else(|_| cache_path(path), |canonical| cache_path(&canonical))
}

fn cache_path(path: &Path) -> String {
    normalize_cache_path(&path.to_string_lossy(), cfg!(windows))
}

fn normalize_cache_path(path: &str, windows: bool) -> String {
    if windows {
        let mut path = compiler_path(path);
        if matches!(path.as_bytes(), [drive, b':', b'/', ..] if drive.is_ascii_alphabetic()) {
            path[..1].make_ascii_uppercase();
        }
        path
    } else {
        path.to_owned()
    }
}

const LAST_MIRROR_MARKER: &str = ".sace-last-mirror";

/// Cargo's target lock is held by the caller. A mirror switch can change every package's
/// sources. A recapture in the same mirror only needs to dirty the selected primary packages,
/// so unchanged projected dependencies stay fresh.
fn prepare_shared_target(mirror: &Mirror, ctx: &Ctx<'_>, force: bool) {
    let current = cache_path_key(&mirror.scratch);
    let same_mirror =
        fs::read_to_string(ctx.target_dir.join(LAST_MIRROR_MARKER)).is_ok_and(|last| {
            let last = Path::new(last.trim_end());
            cache_path(last) == current || (last.is_absolute() && cache_path_key(last) == current)
        });
    if force || !same_mirror {
        let selected = if same_mirror {
            mirror.scope.as_ref()
        } else {
            None
        };
        touch_overlay(mirror, ctx.projections, selected);
    }
}

fn run_cargo(mirror: &Mirror, ctx: &Ctx<'_>, capture: Option<&Path>) -> CargoRun {
    let target_dir = ctx.target_dir.clone();
    // An incremental snapshot check can legitimately have fresh units. Leave their
    // mtimes alone and let the capture path fall back to warm Cargo when needed.
    let snapshot_backed = mirror.layout.as_ref() == Some(&ctx.root);
    prepare_shared_target(mirror, ctx, capture.is_some() && !snapshot_backed);
    let mut cmd = cargo_cmd();
    cmd.args(["check", "--message-format=json", "--quiet"]);
    if mirror.workspace_mode {
        match &mirror.scope {
            Some(scope) => {
                for pkg in &scope.selected {
                    cmd.arg("-p").arg(pkg);
                }
            }
            None => {
                cmd.arg("--workspace");
            }
        }
    }
    if ctx.all_targets {
        cmd.arg("--all-targets");
    }
    if std::env::var("SACE_RS_OFFLINE").is_ok_and(|v| v == "1") {
        cmd.arg("--offline");
    }
    cmd.current_dir(&mirror.scratch)
        .env("CARGO_TARGET_DIR", &target_dir);
    if let Some(dir) = capture {
        // Only an executable that runs `crate::rustc_wrapper_entry` first answers the
        // `RUSTC_WRAPPER` protocol (a test harness or a host without the hook would not).
        let wrapper = if crate::wrapper_capable() {
            std::env::current_exe()
        } else {
            Err(std::io::Error::other(
                "this executable does not install the RUSTC_WRAPPER hook",
            ))
        };
        match wrapper {
            Ok(me) => {
                cmd.env("RUSTC_WRAPPER", me)
                    .env(rustc_direct::CAPTURE_ENV, dir)
                    .env_remove("RUSTC_WORKSPACE_WRAPPER");
            }
            Err(e) => {
                eprintln!("sace-adapter-rs: no current_exe for capture ({e}); plain cargo check");
            }
        }
    }
    note_cargo_start();
    let output = cmd.output();
    let output = match output {
        Ok(o) => o,
        Err(e) => {
            return CargoRun {
                diags: vec![adapter_diag(format!(
                    "failed to run `{} check`: {e} (fail-closed)",
                    cargo_bin()
                ))],
                success: false,
                stdout: String::new(),
            };
        }
    };
    let _ = fs::write(
        target_dir.join(LAST_MIRROR_MARKER),
        cache_path_key(&mirror.scratch),
    );
    let stdout = String::from_utf8_lossy(&output.stdout).to_string();
    let mut diags = Vec::new();
    let mut build_ok = None;
    for line in stdout.lines() {
        let Ok(v) = serde_json::from_str::<Value>(line) else {
            continue;
        };
        match v["reason"].as_str() {
            Some("compiler-message") => {
                if let Some(d) =
                    rustc_to_diag(&v["message"], mirror, ctx.projections, ctx.ctr_of_path)
                {
                    diags.push(d);
                }
            }
            Some("build-finished") => build_ok = v["success"].as_bool(),
            _ => {}
        }
    }
    let success = output.status.success() && build_ok == Some(true);
    if diags.is_empty() && !success {
        let stderr = String::from_utf8_lossy(&output.stderr);
        let tail: Vec<&str> = stderr
            .lines()
            .rev()
            .take(20)
            .collect::<Vec<_>>()
            .into_iter()
            .rev()
            .collect();
        diags.push(adapter_diag(format!(
            "`cargo check` failed without rustc diagnostics (fail-closed): {}",
            tail.join("\n")
        )));
    }
    CargoRun {
        diags,
        success,
        stdout,
    }
}

fn cargo_engine(state: &mut CheckState, ctx: &Ctx<'_>, v: &mut Validation) -> Vec<Diagnostic> {
    let mut mirror = match sync_mirror(
        state,
        &ctx.root,
        &ctx.manifest_dir,
        ctx.projections,
        ctx.deleted,
        "crate",
    ) {
        Ok(m) => m,
        Err(e) => {
            return vec![adapter_diag(format!(
                "cargo scratch mirror failed (fail-closed): {e}"
            ))];
        }
    };
    mirror.scope = PackageScope::for_check(state, ctx, &mirror);
    v.packages = mirror.scope.as_ref().map(|s| s.selected.clone());
    let t = monotonic_now();
    let run = run_cargo(&mirror, ctx, None);
    v.rustc_ms = Some(millis_since(t));
    v.backend = "cargo".into();
    run.diags
}

/// Force cargo to re-run rustc for every unit that contains an overlay file (a capture needs the
/// invocation even when cargo would consider the unit fresh).
fn touch_overlay(
    mirror: &Mirror,
    projections: &BTreeMap<String, Projection>,
    selected: Option<&PackageScope>,
) {
    let t = wall_now();
    for path in projections.keys() {
        let p = if let Some(relative) = mirror.paths.to_mirror(path) {
            if selected.is_some_and(|scope| !scope.selects(&relative)) {
                continue;
            }
            mirror.scratch.join(relative)
        } else if let Some(layout) = &mirror.layout
            && selected.is_none()
            && mirror.is_external(path)
        {
            layout.join(path)
        } else {
            continue;
        };
        if let Ok(f) = fs::File::options().write(true).open(&p) {
            let previous = f.metadata().and_then(|meta| meta.modified()).ok();
            let _ = f.set_modified(t);
            drop(f);
            // A touch must still move it forward when `t` does not (#284).
            ensure_mtime_advanced(&p, previous);
        }
    }
}

/// Direct `rustc` (`auto` / `rustc`): replay captured flags while the dependency fingerprint is
/// unchanged; otherwise (cold, drift, any replay error) re-capture through a real `cargo check`,
/// whose own diagnostics are the verdict for this call.
fn rustc_engine(state: &mut CheckState, ctx: &Ctx<'_>, v: &mut Validation) -> Vec<Diagnostic> {
    let mut mirror = match sync_mirror(
        state,
        &ctx.root,
        &ctx.manifest_dir,
        ctx.projections,
        ctx.deleted,
        "crate",
    ) {
        Ok(m) => m,
        Err(e) => {
            return vec![adapter_diag(format!(
                "cargo scratch mirror failed (fail-closed): {e}"
            ))];
        }
    };
    mirror.scope = PackageScope::for_check(state, ctx, &mirror);
    v.packages = mirror.scope.as_ref().map(|s| s.selected.clone());
    // Captured units depend on the package selection: one cache entry per selection.
    let key = format!(
        "{}|all_targets={}|packages={}",
        mirror.scratch.display(),
        ctx.all_targets,
        mirror
            .scope
            .as_ref()
            .map_or_else(|| "*".to_string(), |s| s.selected.join(","))
    );
    let t = monotonic_now();
    let why = match state.flags.get(&key) {
        None => "no captured flags".to_string(),
        Some(entry) => {
            let fp = scoped_fingerprint(&mirror, ctx, &entry.units, &entry.dep_artifacts);
            if fp == entry.fingerprint {
                match rustc_direct::run_direct(&entry.units, &ctx.scratch_parent.join("direct-out"))
                {
                    Ok(msgs) => {
                        v.rustc_ms = Some(millis_since(t));
                        v.backend = "rustc-direct".into();
                        return msgs
                            .iter()
                            .filter_map(|m| {
                                rustc_to_diag(m, &mirror, ctx.projections, ctx.ctr_of_path)
                            })
                            .collect();
                    }
                    Err(e) => {
                        state.flags.remove(&key);
                        format!("direct rustc replay rejected: {e}")
                    }
                }
            } else {
                state.flags.remove(&key);
                "dependency fingerprint changed".to_string()
            }
        }
    };
    let cap_dir = ctx.scratch_parent.join("capture");
    let _ = fs::remove_dir_all(&cap_dir);
    if let Err(e) = fs::create_dir_all(&cap_dir) {
        return vec![adapter_diag(format!(
            "cannot create capture dir: {e} (fail-closed)"
        ))];
    }
    let run = run_cargo(&mirror, ctx, Some(&cap_dir));
    v.rustc_ms = Some(millis_since(t));
    v.backend = "cargo-capture".into();
    // Primary = the selected packages' manifests; an unselected member is a prebuilt dependency.
    let primary = |manifest: &Path| {
        let path = compiler_path(&manifest.to_string_lossy());
        compiler_relative_to(&path, &mirror.scratch)
            .is_some_and(|rel| mirror.scope.as_ref().is_none_or(|scope| scope.selects(rel)))
    };
    let cached = if !run.success {
        "not cached: build failed".to_string()
    } else if rustc_direct::capture_incomplete_by(&run.stdout, primary) {
        "not cached: a primary unit stayed fresh".to_string()
    } else {
        match rustc_direct::read_captures(&cap_dir) {
            Ok(units) if !units.is_empty() => {
                let arts = rustc_direct::dependency_artifacts_by(&run.stdout, primary);
                match rustc_direct::replay_safe(&units, &arts) {
                    Ok(()) => {
                        let fp = scoped_fingerprint(&mirror, ctx, &units, &arts);
                        let n = units.len();
                        state.flags.insert(key, units, arts, fp);
                        format!("cached {n} unit(s)")
                    }
                    Err(e) => format!("not cached (replay unsafe): {e}"),
                }
            }
            Ok(_) => "not cached: no invocation captured".to_string(),
            Err(e) => format!("not cached: {e}"),
        }
    };
    v.note = Some(format!("{why}; {cached}"));
    run.diags
}

/// The replay cache key: [`rustc_direct::fingerprint`] plus the snapshot text of every file
/// replay does not recompile from source but is built from: members outside the `-p` selection,
/// and the external path packages of a nested workspace ([`Mirror::layout`]), whose edits must
/// force a re-capture instead of a replay against a stale dependency artifact.
fn scoped_fingerprint(
    mirror: &Mirror,
    ctx: &Ctx<'_>,
    units: &[rustc_direct::Invocation],
    dep_artifacts: &BTreeSet<String>,
) -> String {
    let base = rustc_direct::fingerprint(&mirror.scratch, units, dep_artifacts);
    let prebuilt = |path: &str| {
        if mirror.is_external(path) {
            return Some(format!("external:{path}"));
        }
        let relative = mirror.paths.to_mirror(path)?;
        mirror
            .scope
            .as_ref()
            .is_some_and(|scope| !scope.selects(&relative))
            .then_some(relative)
    };
    let mut s = base;
    let package_dirs: BTreeSet<&String> = units
        .iter()
        .filter_map(|unit| unit.env.get("CARGO_MANIFEST_DIR"))
        .collect();
    for dir in package_dirs {
        let manifest = Path::new(dir).join("Cargo.toml");
        let hash = fs::read(&manifest).map_or_else(|_| "missing".into(), |b| sha256_hex(&b));
        _ = write!(s, "\n{}|{hash}", manifest.display());
    }
    let local_root = mirror
        .layout
        .clone()
        .unwrap_or_else(|| mirror.scratch.join(&mirror.paths.root_prefix));
    for directory in &mirror.external {
        let manifest = local_root.join(directory).join("Cargo.toml");
        if let Ok(bytes) = fs::read(manifest) {
            _ = write!(s, "\nmanifest:{directory}|{}", sha256_hex(&bytes));
        }
    }
    for (path, p) in ctx.projections {
        let build_config = PackageScope::is_build_config(path)
            && (mirror.paths.to_mirror(path).is_some() || mirror.is_external(path));
        if let Some(rel) = build_config
            .then(|| path.clone())
            .or_else(|| prebuilt(path))
        {
            _ = write!(s, "\n{rel}|{}", sha256_hex(p.text.as_bytes()));
        }
    }
    for path in ctx.deleted {
        if let Some(rel) = prebuilt(path) {
            _ = write!(s, "\n{rel}|deleted");
        }
    }
    sha256_hex(s.as_bytes())
}

/// RA error codes that may reject an edit without rustc: real rustc error codes and syntax
/// errors. Anything RA-specific is "uncertain" and escalates to rustc instead.
fn ra_code_trusted(code: &str) -> bool {
    code == "syntax-error"
        || (code.len() == 5
            && code.starts_with('E')
            && code[1..].bytes().all(|b| b.is_ascii_digit()))
}

/// Files of non-lib/bin targets are only type-checked by cargo with `--all-targets`.
fn is_aux_target_file(rel_to_manifest: &str) -> bool {
    ["tests/", "benches/", "examples/"]
        .iter()
        .any(|d| rel_to_manifest.starts_with(d))
}

/// The first compile-time input of `projections` (a non-Rust file that is not build
/// configuration: an `include_str!` / `include_bytes!` / `include!` target the router
/// materialized, #188) whose bytes differ from rust-analyzer's view of it, the base mirror at
/// `root` (or that lies outside that mirror). rust-analyzer only overlays Rust documents and
/// reads every other file from that view, so its verdict is trusted when this is `None`: inputs
/// identical to the checkout no longer disable it, while a SACE-only or edited one still
/// escalates to rustc.
fn stale_compile_time_input(
    projections: &BTreeMap<String, Projection>,
    paths: &PathMap,
    root: &Path,
) -> Option<String> {
    projections
        .iter()
        .filter(|(path, _)| !import::is_rs_path(path) && !PackageScope::is_build_config(path))
        .find(|(path, projection)| {
            paths.to_mirror(path).is_none_or(|rel| {
                fs::read(root.join(rel)).ok().as_deref() != Some(projection.text.as_bytes())
            })
        })
        .map(|(path, _)| path.clone())
}

/// Warm rust-analyzer. `Ok` only for a trusted verdict; every other outcome is an `RaError` the
/// caller escalates on.
fn ra_engine(
    state: &mut CheckState,
    ctx: &Ctx<'_>,
    v: &mut Validation,
) -> Result<Vec<Diagnostic>, RaError> {
    let snapshot_backed = state.snapshot_mirrors.contains_key(&ctx.root);
    if snapshot_backed && !ctx.deleted.is_empty() {
        return Err(RaError::Unsuitable(
            "snapshot deletes require Cargo validation".into(),
        ));
    }
    let cfg = RaConfig::from_env();
    let mirror = sync_mirror(
        state,
        &ctx.root,
        &ctx.manifest_dir,
        &BTreeMap::new(),
        &BTreeSet::new(),
        "ra",
    )
    .map_err(|e| RaError::Unsuitable(format!("rust-analyzer base mirror: {e}")))?;
    // RA overlays only documents inside the workspace; an edited external path package would be
    // analysed at its on-disk version and could fast-reject a correct edit.
    let source_root = state
        .snapshot_mirrors
        .get(&ctx.root)
        .map_or(ctx.root.as_path(), |m| m.source_root.as_path());
    if mirror.external_edited(source_root, ctx.projections, ctx.deleted) {
        return Err(RaError::Unsuitable(
            "the change edits a path dependency outside the nested workspace".into(),
        ));
    }
    let root = mirror.scratch.clone();
    if let Some(input) = stale_compile_time_input(ctx.projections, &mirror.paths, &root) {
        return Err(RaError::Unsuitable(format!(
            "compile-time input `{input}` differs from rust-analyzer's on-disk view; rustc checks it"
        )));
    }
    let manifest_hash = state.snapshot_mirrors.get(&ctx.root).map_or_else(
        || sha256_hex(&fs::read(root.join("Cargo.toml")).unwrap_or_default()),
        |mirror| mirror.build_inputs_key.clone(),
    );
    // `cfg(test)` is sticky per warm daemon: once it analyses test code, keep it for lib-only
    // calls too (a stricter superset view), instead of restarting a cold daemon every time calls
    // alternate between test and non-test edits.
    let key_for = |tests: bool| format!("{}|all_targets={tests}", root.display());
    let ra_tests = ctx.all_targets
        || state
            .ra
            .as_ref()
            .is_some_and(|slot| slot.key == key_for(true));
    let key = key_for(ra_tests);
    let spawn = |state: &mut CheckState, key: &str, hash: &str| -> Result<(), RaError> {
        let bin = ra_daemon::locate_rust_analyzer(&cargo_bin(), &ctx.manifest_dir);
        let target = ctx.target_dir.join("rust-analyzer");
        let daemon = RaDaemon::spawn(
            &bin,
            &root,
            &ra_daemon::init_options(&target, ra_tests),
            hash.to_string(),
            &cfg,
        )?;
        state.ra = Some(RaSlot {
            key: key.to_string(),
            daemon,
        });
        Ok(())
    };
    if let Some(slot) = state.ra.take() {
        if slot.key == key && slot.daemon.manifest_hash == manifest_hash {
            state.ra = Some(slot);
        } else {
            let same_crate = slot.key == key;
            slot.daemon.shutdown();
            if same_crate {
                // Manifest / crate-graph change: restart now so it warms while rustc answers.
                spawn(state, &key, &manifest_hash)?;
                return Err(RaError::NotReady(
                    "manifest changed (new crate graph); daemon restarted".into(),
                ));
            }
        }
    }
    if state.ra.is_none() {
        spawn(state, &key, &manifest_hash)?;
    }
    let Some(slot) = state.ra.as_mut() else {
        return Err(RaError::Fault("daemon slot vanished".into()));
    };
    let d = &mut slot.daemon;
    v.ra_pid = Some(d.pid());

    // RA's view = on-disk base mirror + open overlays for every projected file that differs.
    let mut want: BTreeMap<String, String> = BTreeMap::new();
    let mut files: Vec<String> = Vec::new();
    for (path, p) in ctx.projections {
        if !import::is_rs_path(path) {
            continue;
        }
        let Some(rel) = mirror.paths.to_mirror(path) else {
            continue;
        };
        if snapshot_backed
            || fs::read_to_string(root.join(&rel)).ok().as_deref() != Some(p.text.as_str())
        {
            want.insert(rel.clone(), p.text.clone());
        }
        if ctx.all_targets || !is_aux_target_file(&rel) {
            files.push(rel);
        }
    }
    let mut base = |rel: &str| fs::read_to_string(root.join(rel)).ok();

    let result = d
        .wait_ready()
        .and_then(|()| d.diagnostics(&want, &mut base, &files, &cfg));
    v.ra_requests = Some(d.requests);
    v.ra_open_docs = Some(d.vfs.open_count());
    v.ra_stale_discarded = Some(d.stale_discarded);
    let healthy = d.health_ok();
    let health = d.health_summary();
    let budget = d.over_budget(&cfg);
    v.ra_rss_kib = d.last_rss_kib;
    match &result {
        Err(RaError::Fault(_)) => {
            state.ra = None; // Drop kills + reaps the child
        }
        _ => {
            if let Some(reason) = budget
                && let Some(slot) = state.ra.take()
            {
                slot.daemon.shutdown();
                v.note = Some(format!("rust-analyzer recycled: {reason}"));
            }
        }
    }
    let per_file = result?;
    if !healthy {
        return Err(RaError::Unsuitable(format!(
            "rust-analyzer health is `{health}`"
        )));
    }

    let mut diags = Vec::new();
    let mut untrusted = BTreeSet::new();
    for (rel, items) in per_file {
        let path = mirror.paths.to_snapshot(&rel);
        for item in items {
            if item["severity"].as_i64() != Some(1) {
                continue;
            }
            let code = match &item["code"] {
                Value::String(s) => s.clone(),
                Value::Number(n) => n.to_string(),
                _ => String::new(),
            };
            if !ra_code_trusted(&code) {
                untrusted.insert(if code.is_empty() {
                    "<none>".into()
                } else {
                    code.clone()
                });
                continue;
            }
            let line = u32::try_from(item["range"]["start"]["line"].as_u64().unwrap_or(0))
                .unwrap_or(u32::MAX - 1)
                + 1;
            let msg = item["message"].as_str().unwrap_or("").replace('\n', " ");
            let message = format!("error[{code}]: {msg} (rust-analyzer, {path}:{line})");
            match (ctx.projections.get(&path), ctx.ctr_of_path.get(&path)) {
                (Some(p), Some(cid)) => {
                    let column = item["range"]["start"]["character"]
                        .as_u64()
                        .and_then(|n| usize::try_from(n).ok());
                    let (sid, l) = column.map_or_else(
                        || locate(p, cid, line),
                        |column| crate::project::locate_utf16(p, cid, line, column),
                    );
                    diags.push(diag(&sid, l, message, None));
                }
                _ => diags.push(diag(CRATE_SYM, line, message, None)),
            }
        }
    }
    if !untrusted.is_empty() {
        return Err(RaError::Unsuitable(format!(
            "rust-analyzer-specific error diagnostics {untrusted:?}"
        )));
    }
    Ok(diags)
}

#[cfg(test)]
pub(crate) fn validate_scoped(
    state: &mut CheckState,
    snap: &Snapshot,
    to_check: &BTreeSet<String>,
    engine: Engine,
) -> Validation {
    validate_scoped_with_hints(state, snap, to_check, engine, ValidateHints::default())
}

/// Optional proof from the transaction validator, which can compare with the actual base.
/// The adapter's overlay alone cannot establish that a Rust contract stayed the same.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct ValidateHints {
    pub direct_packages_only: bool,
    /// An interactive check that `commit` repeats without it (`ValidationHints::advisory`):
    /// edits invisible to other crates by name may skip reverse dependents (#281).
    pub advisory: bool,
}

pub(crate) fn validate_scoped_with_hints(
    state: &mut CheckState,
    snap: &Snapshot,
    to_check: &BTreeSet<String>,
    engine: Engine,
    hints: ValidateHints,
) -> Validation {
    let t0 = monotonic_now();
    let mut v = Validation::new(engine);
    let mut diags = validate_inner(state, snap, to_check, &mut v, hints);
    diags.sort_by(|a, b| {
        (&a.symbol_id, a.line, &a.message).cmp(&(&b.symbol_id, b.line, &b.message))
    });
    diags.dedup();
    v.diagnostics = diags;
    v.backend_ms = millis_since(t0);
    v
}

fn validate_inner(
    state: &mut CheckState,
    snap: &Snapshot,
    to_check: &BTreeSet<String>,
    v: &mut Validation,
    hints: ValidateHints,
) -> Vec<Diagnostic> {
    let pre = syntactic_checks(snap, to_check);
    if !pre.is_empty() {
        return pre;
    }

    // Project every Rust container, and make sure each projected file parses as a whole.
    let mut projections: BTreeMap<String, Projection> = BTreeMap::new();
    let mut ctr_of_path: BTreeMap<String, String> = BTreeMap::new();
    let mut out = Vec::new();
    let by_container = snap.symbols_by_container();
    // Bounded, but never below the crate's own file count: a memo smaller than the crate would be
    // cleared on every call and re-parse every file of a large crate on every validate.
    let memo_cap = 4096usize.max(2 * snap.containers.len());
    for c in rust_containers(snap) {
        let syms = by_container
            .get(c.container_id.as_str())
            .map(Vec::as_slice)
            .unwrap_or_default();
        match project_with(snap, &c.container_id, syms) {
            Ok(mut p) => {
                p.path = compiler_path(&p.path);
                let verdict = match state.parse_memo.get(&p.path) {
                    Some((text, v)) if *text == p.text => v.clone(),
                    _ => {
                        let v = syn::parse_file(&p.text)
                            .err()
                            .map(|e| (line_u32(e.span().start().line), e.to_string()));
                        if state.parse_memo.len() >= memo_cap {
                            state.parse_memo.clear();
                        }
                        state
                            .parse_memo
                            .insert(p.path.clone(), (p.text.clone(), v.clone()));
                        v
                    }
                };
                if let Some((err_line, e)) = verdict {
                    let (sid, line) = locate(&p, &c.container_id, err_line);
                    out.push(diag(
                        &sid,
                        line,
                        format!("syntax error in projected {}: {e}", p.path),
                        None,
                    ));
                }
                ctr_of_path.insert(p.path.clone(), c.container_id.clone());
                projections.insert(p.path.clone(), p);
            }
            Err(e) => out.push(diag(&c.container_id, 1, e, None)),
        }
    }
    if !out.is_empty() {
        return out;
    }
    // Fail closed: a live Rust symbol to check must land in some projected file, or the checker
    // would never see it.
    let projected_ctrs: BTreeSet<&String> = ctr_of_path.values().collect();
    for sid in to_check {
        if let Some(sv) = snap.symbols.get(sid)
            && sv.alive
            && sv.language == "rust"
            && !projected_ctrs.contains(&sv.container_id)
        {
            out.push(diag(
                sid,
                1,
                format!("container `{}` of this symbol is not in the snapshot; it cannot be type-checked (fail-closed)", sv.container_id),
                None,
            ));
        }
    }
    if !out.is_empty() {
        return out;
    }
    // Non-Rust files the snapshot carries: build configuration, and the compile-time inputs
    // (`include_str!` / `include_bytes!` / `include!` targets) the router materialized as `text`
    // containers (#188). Both are written into the mirror, but only build configuration decides
    // `--workspace` vs `-p` (`PackageScope::is_build_config`), so an asset never widens the
    // check. A file without a live symbol stays out: a deleted asset fails closed.
    for c in snap.containers.values() {
        let path = compiler_path(&c.path_meta);
        let input = by_container.contains_key(c.container_id.as_str())
            && crate::includes::is_safe_relative(&path);
        if matches!(c.language.as_str(), "config" | "text")
            && (PackageScope::is_build_config(&path) || input)
        {
            let text = by_container
                .get(c.container_id.as_str())
                .into_iter()
                .flatten()
                .map(|sv| sv.body.as_str())
                .collect();
            projections.insert(
                path.clone(),
                Projection {
                    path,
                    text,
                    map: Vec::new(),
                },
            );
        }
    }
    if projections.is_empty() {
        return Vec::new();
    }

    let graph_manifests = projections.keys().any(|p| is_cargo_manifest(p));
    let Some(original_root) = pick_root(&state.meta.roots, snap) else {
        return vec![diag(
            ADAPTER_SYM,
            1,
            "cannot locate the Cargo manifest for this snapshot: no known import root contains its files (fail-closed)".into(),
            Some("import the repo through this adapter process or set SACE_REPO_ROOT".into()),
        )];
    };

    // One check per Cargo manifest that owns a checked file (normally exactly one; a commit that
    // spans two workspaces of a multi-workspace repo gets two). Each group mirrors and checks
    // only its own workspace; any failing group fails the whole validation.
    let override_all = all_targets_override();
    let test_only = test_only_containers(snap);
    for c in rust_containers(snap) {
        let path = compiler_path(&c.path_meta);
        if state.ctr_paths.get(&c.container_id) != Some(&path) {
            state.ctr_paths.insert(c.container_id.clone(), path);
        }
    }
    let deleted: BTreeSet<String> = to_check
        .iter()
        .filter_map(|sid| snap.symbols.get(sid))
        .filter(|sv| !sv.alive && !snap.containers.contains_key(&sv.container_id))
        .filter_map(|sv| deleted_container_path(state, &original_root, &sv.container_id))
        .collect();
    // Cargo must resolve workspace membership against the same files it will compile.
    let snapshot_mirror = if graph_manifests {
        match sync_snapshot_mirror(state, &original_root, &projections, &deleted) {
            Ok(mirror) => Some(mirror),
            Err(e) => {
                return vec![adapter_diag(format!(
                    "snapshot mirror failed (fail-closed): {e}"
                ))];
            }
        }
    } else {
        None
    };
    let root = snapshot_mirror
        .as_ref()
        .map_or_else(|| original_root.clone(), |mirror| mirror.root.clone());
    let legacy = if graph_manifests {
        projections.contains_key("Cargo.toml").then(|| root.clone())
    } else {
        find_manifest_dir(&root)
    };
    // Per manifest: (wants test targets, snapshot paths of the files its checked symbols live in).
    let mut groups: BTreeMap<PathBuf, (bool, BTreeSet<String>)> = BTreeMap::new();
    // A changed file that cannot be attributed (an unroutable tombstone) or build configuration
    // (a `Cargo.toml` / `Cargo.lock` container of another language) keeps `--workspace`.
    let mut unscoped = false;
    let mut direct_packages_only = hints.direct_packages_only && !to_check.is_empty();
    // #281: an interactive check of crate-private edits only needs their own crates.
    let mut private_only = hints.advisory && !to_check.is_empty();
    for sid in to_check {
        let Some(sv) = snap.symbols.get(sid) else {
            direct_packages_only = false;
            private_only = false;
            continue;
        };
        if let Some(c) = snap.containers.get(&sv.container_id)
            && PackageScope::is_build_config(&c.path_meta)
        {
            unscoped = true;
            direct_packages_only = false;
            private_only = false;
            let path = compiler_path(&c.path_meta);
            if let Ok(manifest) =
                manifest_for_file(&mut state.meta, legacy.as_deref(), &root.join(&path))
            {
                groups.entry(manifest).or_default().0 = true;
            }
        }
        if sv.language != "rust" {
            direct_packages_only = false;
            private_only = false;
            continue;
        }
        if direct_packages_only && !is_direct_only_safe_rust_symbol(snap, sv) {
            direct_packages_only = false;
        }
        if private_only && !is_crate_private_rust_symbol(snap, sv) {
            private_only = false;
        }
        // Deleted symbols are grouped too: a delete inside a nested workspace must be checked
        // against THAT workspace even when no live symbol of it is in `to_check`. A whole-file
        // delete leaves tombstones whose container is gone: route them by the container's last
        // known path, and take the file out of the mirror (or a dangling `mod x;` would still
        // compile against the copy on disk).
        let path_meta = match snap.containers.get(&sv.container_id) {
            Some(c) if c.language == "rust" => compiler_path(&c.path_meta),
            None if !sv.alive => {
                if let Some(p) = deleted_container_path(state, &original_root, &sv.container_id) {
                    p
                } else {
                    unscoped = true;
                    continue;
                }
            }
            _ => continue,
        };
        let file = root.join(&path_meta);
        let manifest = match manifest_for_file(&mut state.meta, legacy.as_deref(), &file) {
            Ok(m) => m,
            Err(e) => {
                return vec![diag(
                    sid,
                    1,
                    format!("cannot locate the Cargo manifest of {path_meta}: {e} (fail-closed)"),
                    None,
                )];
            }
        };
        let tests = mentions_test_cfg(&sv.body)
            || in_aux_target(&file)
            || test_only.contains(&sv.container_id);
        let group = groups.entry(manifest).or_default();
        group.0 |= tests;
        group.1.insert(path_meta);
    }
    if groups.is_empty() {
        let Some(m) = legacy.clone() else {
            return vec![adapter_diag(
                "no Cargo.toml at or above the import root (fail-closed)".into(),
            )];
        };
        groups.insert(m, (false, BTreeSet::new()));
    }
    let mut diags = Vec::new();
    for (manifest_dir, (wants_tests, touched)) in groups {
        // Every group sees every projection: its own files map into the mirror, and a nested
        // workspace's external path packages are overlaid from the same map (#92).
        let all_targets = override_all.unwrap_or(wants_tests);
        let original_manifest = match manifest_dir.strip_prefix(&root) {
            Ok(rel) if rel.as_os_str().is_empty() => original_root.clone(),
            Ok(rel) => original_root.join(rel),
            Err(_) => manifest_dir.clone(),
        };
        let ctx = Ctx {
            root: root.clone(),
            scratch_parent: state
                .scratch_root()
                .join(manifest_cache_key(&original_manifest)),
            target_dir: target_dir_for(state, &original_manifest),
            manifest_dir,
            projections: &projections,
            ctr_of_path: &ctr_of_path,
            deleted: &deleted,
            all_targets,
            touched: (!unscoped).then_some(&touched),
            hints: ValidateHints {
                // Either proof narrows to the owning packages; `for_check` still widens for
                // deletes, non-`.rs` inputs, build scripts and proc-macro crates.
                direct_packages_only: direct_packages_only || private_only,
                advisory: hints.advisory,
            },
        };
        let manifest_count = v.manifest_dirs.len();
        diags.extend(validate_group(state, v, &ctx));
        if let Some(last) = v.manifest_dirs.get_mut(manifest_count) {
            *last = original_manifest.to_string_lossy().into_owned();
        }
    }
    diags
}

/// Whether no OTHER crate can name `sv` (#281): a Rust function, inherent method, `struct`,
/// `enum` or `union` that is not `pub` (private, `pub(crate)`, `pub(super)`, `pub(in …)`), not
/// exported by attribute (`#[macro_export]`, `#[no_mangle]`, `#[export_name]`, proc macros) and
/// not a trait-impl or trait member (public through its trait). Every other kind fails closed:
/// `const` values, type aliases, `mod` declarations, `impl` blocks and macros reach other crates
/// even when not `pub`.
///
/// Advisory checks only: a crate-private type or `async fn` can still change the auto traits
/// (`Send` / `Sync`) of a public type or future, which `commit`'s full check catches.
fn is_crate_private_rust_symbol(snap: &Snapshot, sv: &crate::model::SymbolVersion) -> bool {
    const EXPORTS: [&str; 4] = ["macro_export", "no_mangle", "export_name", "proc_macro"];
    if sv.language != "rust"
        || sv.visibility == "pub"
        || !matches!(sv.kind.as_str(), "function" | "struct" | "enum" | "union")
        || EXPORTS.iter().any(|export| sv.body.contains(export))
    {
        return false;
    }
    match &sv.parent_id {
        None => true,
        Some(parent_id) => snap.symbols.get(parent_id).is_some_and(|parent| {
            parent.kind == "impl"
                && matches!(
                    parse_single_item(&parent.body),
                    Ok(syn::Item::Impl(block)) if block.trait_.is_none()
                )
        }),
    }
}

/// Whether a Rust symbol's body edit is guaranteed not to alter downstream crate compilation when
/// its syntactic contract surface is unchanged.
///
/// Fails closed (returns `false`) for:
/// - dead or non-Rust symbols,
/// - non-function items (`mod`, `const`, `static`, `type`, `struct`, `enum`, `trait`, `impl`,
///   macros, etc. — e.g. `const` initializers and inline `mod { ... }` bodies affect downstream
///   crates even when `extract::surface_for` is unchanged),
/// - `trait` default methods (downstream impls inherit their bodies),
/// - `const fn` (body changes affect downstream const evaluation),
/// - `async fn` and return-position `impl Trait` (body changes alter inferred opaque auto-traits
///   like `Send`/`Sync` and lifetime captures), and
/// - `#[proc_macro*]` functions (token expansion affects downstream crates).
fn is_direct_only_safe_rust_symbol(snap: &Snapshot, sv: &crate::model::SymbolVersion) -> bool {
    if !sv.alive || sv.language != "rust" {
        return false;
    }
    let has_proc_macro_attr = |attrs: &[syn::Attribute]| {
        attrs.iter().any(|attr| {
            attr.path().segments.last().is_some_and(|seg| {
                matches!(
                    seg.ident.to_string().as_str(),
                    "proc_macro" | "proc_macro_derive" | "proc_macro_attribute"
                )
            })
        })
    };
    let sig_is_safe = |sig: &syn::Signature| {
        if sig.constness.is_some() || sig.asyncness.is_some() {
            return false;
        }
        match &sig.output {
            syn::ReturnType::Default => true,
            syn::ReturnType::Type(_, ty) => !type_contains_impl_trait(ty),
        }
    };
    if let Some(parent_id) = &sv.parent_id {
        let parent_is_impl = snap
            .symbols
            .get(parent_id)
            .is_some_and(|parent| parent.kind == "impl");
        if !parent_is_impl {
            return false;
        }
        let Ok(syn::ImplItem::Fn(method)) = crate::extract::parse_impl_member(&sv.body) else {
            return false;
        };
        !has_proc_macro_attr(&method.attrs) && sig_is_safe(&method.sig)
    } else {
        let Ok(syn::Item::Fn(func)) = parse_single_item(&sv.body) else {
            return false;
        };
        !has_proc_macro_attr(&func.attrs) && sig_is_safe(&func.sig)
    }
}

/// Whether `ty` contains any return-position `impl Trait` opaque type.
fn type_contains_impl_trait(ty: &syn::Type) -> bool {
    use syn::visit::{self, Visit};

    struct Finder {
        found: bool,
    }

    impl<'ast> Visit<'ast> for Finder {
        fn visit_type_impl_trait(&mut self, _: &'ast syn::TypeImplTrait) {
            self.found = true;
        }
    }

    let mut finder = Finder { found: false };
    visit::visit_type(&mut finder, ty);
    finder.found
}

/// Validate one manifest group: lock its scratch and target dirs (in that order, released before
/// the next group), then run the selected engine.
fn validate_group(state: &mut CheckState, v: &mut Validation, ctx: &Ctx<'_>) -> Vec<Diagnostic> {
    let _ = fs::create_dir_all(&ctx.scratch_parent);
    let lock = match fs::OpenOptions::new()
        .create(true)
        .truncate(false)
        .write(true)
        .open(ctx.scratch_parent.join(".sace.lock"))
    {
        Ok(f) => f,
        Err(e) => return vec![adapter_diag(format!("cannot open scratch lock: {e}"))],
    };
    if let Err(e) = lock.lock() {
        return vec![adapter_diag(format!("cannot lock scratch dir: {e}"))];
    }
    // Then the target dir shared by every mirror of this manifest (lock order: scratch, target).
    let _ = fs::create_dir_all(&ctx.target_dir);
    let target_lock = match fs::OpenOptions::new()
        .create(true)
        .truncate(false)
        .write(true)
        .open(ctx.target_dir.join(".sace-target.lock"))
    {
        Ok(f) => f,
        Err(e) => return vec![adapter_diag(format!("cannot open target lock: {e}"))],
    };
    if let Err(e) = target_lock.lock() {
        return vec![adapter_diag(format!("cannot lock target dir: {e}"))];
    }
    v.all_targets |= ctx.all_targets;
    v.manifest_dirs
        .push(ctx.manifest_dir.to_string_lossy().into_owned());
    let diags = match v.engine {
        Engine::Cargo => cargo_engine(state, ctx, v),
        Engine::Auto | Engine::Rustc => rustc_engine(state, ctx, v),
        Engine::Ra | Engine::Hybrid => {
            let t = monotonic_now();
            let ra = ra_engine(state, ctx, v);
            v.ra_ms = Some(millis_since(t));
            match ra {
                Ok(d) if v.engine == Engine::Ra => {
                    v.backend = "ra".into();
                    v.soundness = "TypecheckOnly";
                    d
                }
                Ok(d) if !d.is_empty() => {
                    // Hybrid fast reject: trusted rustc-coded errors, no rustc spawned.
                    v.backend = "ra".into();
                    d
                }
                Ok(_) => {
                    let d = rustc_engine(state, ctx, v);
                    v.backend = format!("ra+{}", v.backend);
                    d
                }
                Err(e) => {
                    v.ra_fault = Some(e.describe());
                    v.escalated = true;
                    rustc_engine(state, ctx, v)
                }
            }
        }
    };
    drop(target_lock);
    drop(lock);
    diags
}

/// Containers compiled only under `cfg(test)` although none of their own items says so: the
/// file of an out-of-line `#[cfg(test)] mod x;` (`x.rs`, `x/mod.rs`, or its `#[path]`) and every
/// file below that module's directory. Editing one of them, or a symbol they call, must check
/// the test targets (`cargo check --all-targets`), or a test-only error is accepted.
fn test_only_containers(snap: &Snapshot) -> BTreeSet<String> {
    let join = |a: &str, b: &str| {
        if a.is_empty() {
            b.to_string()
        } else {
            format!("{a}/{b}")
        }
    };
    let mut files: BTreeSet<String> = BTreeSet::new();
    let mut dirs: Vec<String> = Vec::new();
    for sv in snap.symbols.values() {
        if !sv.alive || sv.kind != "mod" || !sv.body.contains("test") {
            continue;
        }
        if !mentions_test_cfg(&sv.body) {
            continue;
        }
        let Some(c) = snap.containers.get(&sv.container_id) else {
            continue;
        };
        let Ok(syn::Item::Mod(m)) = parse_single_item(&sv.body) else {
            continue;
        };
        if m.content.is_some() {
            continue; // inline: its own body already mentions `cfg(test)`
        }
        let (dir, file) = c
            .path_meta
            .rsplit_once('/')
            .unwrap_or(("", c.path_meta.as_str()));
        if let Some(p) = path_attr(&m.attrs) {
            files.insert(normalize_rel(&join(dir, &p)));
            continue;
        }
        // Crate roots and `mod.rs` declare children next to themselves; `a.rs` inside `a/`.
        let base = if file == "mod.rs" || module_key_for_path(&c.path_meta).path.is_empty() {
            dir.to_string()
        } else {
            join(dir, file.trim_end_matches(".rs"))
        };
        let child = join(&base, &m.ident.to_string());
        files.insert(format!("{child}.rs"));
        dirs.push(format!("{child}/"));
    }
    rust_containers(snap)
        .filter(|c| {
            files.contains(&c.path_meta) || dirs.iter().any(|d| c.path_meta.starts_with(d.as_str()))
        })
        .map(|c| c.container_id.clone())
        .collect()
}

/// Content key of every `Cargo.toml` that decides which workspace `pkg_dir` belongs to: its
/// own, its workspace root's, and every manifest between it and the import root (an edited
/// `members` / `exclude`, a new outer `[workspace]`). A changed key invalidates the cached
/// `cargo metadata` and workspace membership, so no adapter restart is needed.
fn membership_key(state: &MetaCache, pkg_dir: &Path, ws_root: &Path) -> String {
    let mut dirs: BTreeSet<PathBuf> = BTreeSet::new();
    dirs.insert(pkg_dir.to_path_buf());
    dirs.insert(ws_root.to_path_buf());
    for dir in pkg_dir.ancestors().skip(1) {
        if !state
            .roots
            .iter()
            .chain(state.mirror_keys.keys())
            .any(|r| dir.starts_with(r))
        {
            break;
        }
        dirs.insert(dir.to_path_buf());
    }
    let mut s = state
        .mirror_keys
        .iter()
        .find(|(root, _)| pkg_dir.starts_with(root))
        .map_or_else(String::new, |(_, key)| key.clone());
    for d in dirs {
        let h = fs::read(d.join("Cargo.toml")).map_or_else(|_| "-".into(), |b| sha256_hex(&b));
        _ = writeln!(s, "{}={h}", d.display());
    }
    sha256_hex(s.as_bytes())
}

/// Gitignored, untracked build inputs of `dir` worth mirroring, so a crate that
/// `include_str!`s / `include_bytes!`s / `include!`s a generated file does not falsely fail.
/// Never dot-files or dot-dirs (`.env`, `.idea/`), Cargo build output, or the default vendor /
/// build dirs (`node_modules/`, `dist/`, ...). `SACE_RS_MIRROR_IGNORED`: unset / `smart`: files
/// up to 1 MiB, and a wholly ignored directory only while its files fit 512 files / 8 MiB
/// (larger ones are build or data output); `all`: no size limits; `0` / `off`: none.
fn ignored_base_files(dir: &Path) -> Vec<String> {
    let mode = std::env::var("SACE_RS_MIRROR_IGNORED")
        .unwrap_or_default()
        .trim()
        .to_ascii_lowercase();
    let (file_cap, dir_files, dir_bytes) = match mode.as_str() {
        "0" | "off" | "false" | "no" => return Vec::new(),
        "all" => (u64::MAX, usize::MAX, u64::MAX),
        _ => (1 << 20, 512, 8 << 20),
    };
    let Some(listed) = sace_host::git_ls_files(
        dir,
        &["--others", "--ignored", "--exclude-standard", "--directory"],
        sace_host::DEFAULT_GIT_TIMEOUT,
    ) else {
        return Vec::new();
    };
    let hidden = |rel: &str| rel.split('/').any(|c| c.starts_with('.'));
    let size = |p: &Path| {
        fs::symlink_metadata(p)
            .ok()
            .filter(fs::Metadata::is_file)
            .map(|m| m.len())
            .filter(|n| *n <= file_cap)
    };
    let mut out = Vec::new();
    for rel in listed.paths {
        let trimmed = rel.trim_end_matches('/');
        if trimmed.is_empty()
            || hidden(trimmed)
            || import::untracked_in_skipped_dir(dir, &format!("{trimmed}/_"))
        {
            continue;
        }
        if !rel.ends_with('/') {
            if size(&dir.join(trimmed)).is_some() {
                out.push(trimmed.to_string());
            }
            continue;
        }
        // A wholly ignored directory: mirrored only while it is small.
        let sub = dir.join(trimmed);
        let mut files = Vec::new();
        walk_tree(&sub, &mut files);
        files.retain(|f| !hidden(f) && !import::untracked_in_skipped_dir(&sub, f));
        let mut keep = Vec::new();
        let mut total = 0u64;
        let mut fits = files.len() <= dir_files;
        for f in &files {
            if !fits {
                break;
            }
            if let Some(n) = size(&sub.join(f)) {
                total = total.saturating_add(n);
                keep.push(format!("{trimmed}/{f}"));
            }
            fits = total <= dir_bytes;
        }
        if fits {
            out.extend(keep);
        } else {
            eprintln!(
                "[sace-adapter-rs] not mirroring ignored dir {trimmed}/ ({} files): over the SACE_RS_MIRROR_IGNORED=smart budget",
                files.len()
            );
        }
    }
    out
}

/// The nearest cargo config (`.cargo/config`, else `.cargo/config.toml`, as Cargo prefers)
/// strictly above `manifest_dir` and at or below the import `root`. Cargo reads it when it runs
/// in place; a scratch mirror outside the repository would not see it.
fn ancestor_cargo_config(root: &Path, manifest_dir: &Path) -> Option<PathBuf> {
    if manifest_dir == root || !manifest_dir.starts_with(root) {
        return None;
    }
    for dir in manifest_dir.ancestors().skip(1) {
        for name in ["config", "config.toml"] {
            let p = dir.join(".cargo").join(name);
            if p.is_file() {
                return Some(p);
            }
        }
        if dir == root {
            break;
        }
    }
    None
}

/// `text` (a cargo config) with every relative path string made absolute against `base`, so
/// the config means the same thing from another directory: a string with a `/` that names an
/// existing file or dir (`linker = "scripts/macos_linker"`, a `rustc-wrapper`), or one that
/// names an existing directory (`directory = "vendor"` of a vendored source, `paths`). Bare
/// names looked up on `PATH` (`"cc"`), absolute paths, table headers and the `[env]` table
/// (whose values are not paths unless `relative = true`) are kept byte-for-byte.
fn rewrite_config_paths(text: &str, base: &Path) -> String {
    /// [`rewrite_config_paths`] for one non-header line (TOML basic and literal strings are
    /// single-line).
    fn rewrite_line_paths(line: &str, base: &Path) -> String {
        let mut out = String::with_capacity(line.len());
        let mut rest = line;
        while let Some(i) = rest.find(['"', '\'']) {
            let quote = if rest.as_bytes()[i] == b'"' {
                '"'
            } else {
                '\''
            };
            out.push_str(&rest[..i]);
            let body = &rest[i + 1..];
            let mut end = None;
            let mut escaped = false;
            for (j, c) in body.char_indices() {
                if quote == '"' && escaped {
                    escaped = false;
                } else if quote == '"' && c == '\\' {
                    escaped = true;
                } else if c == quote {
                    end = Some(j);
                    break;
                }
            }
            let Some(j) = end else {
                out.push(quote);
                rest = body;
                continue;
            };
            let lit = &body[..j];
            let resolved = Some(lit)
                .filter(|l| !l.is_empty() && !l.contains('\\') && !Path::new(l).is_absolute())
                .map(|l| (l.contains('/'), base.join(l)))
                .filter(|(slash, p)| (*slash && p.exists()) || p.is_dir())
                .map(|(_, p)| p);
            if let Some(p) = resolved {
                out.push_str(&toml_str(&p.to_string_lossy()));
            } else {
                out.push(quote);
                out.push_str(lit);
                out.push(quote);
            }
            rest = &body[j + 1..];
        }
        out.push_str(rest);
        out
    }

    let mut out = String::with_capacity(text.len());
    let mut in_env = false;
    for line in text.split_inclusive('\n') {
        let head = line.trim_start();
        if head.starts_with('[') {
            let name = head.trim_end().trim_matches(['[', ']', ' ']);
            in_env = name == "env" || name.starts_with("env.");
            out.push_str(line);
            continue;
        }
        if in_env {
            out.push_str(line);
            continue;
        }
        out.push_str(&rewrite_line_paths(line, base));
    }
    out
}

/// Mirror the nearest ancestor cargo config ([`ancestor_cargo_config`]) of a nested workspace
/// into `<scratch_parent>/.cargo/config.toml`, one directory above the mirror, so Cargo merges
/// it UNDER the mirror's own `.cargo/config.toml` exactly as it would in place (never through
/// `--config`, which would outrank `CARGO_TARGET_DIR`). Relative paths are made absolute
/// ([`rewrite_config_paths`]): a repo-local linker wrapper runs in place, with its own mode and
/// siblings. A config that no longer applies is removed.
fn sync_ancestor_config(
    scratch_parent: &Path,
    root: &Path,
    manifest_dir: &Path,
) -> Result<(), String> {
    let dst = scratch_parent.join(".cargo").join("config.toml");
    match ancestor_cargo_config(root, manifest_dir) {
        Some(src) => {
            let text =
                fs::read_to_string(&src).map_err(|e| format!("read {}: {e}", src.display()))?;
            let base = src.parent().and_then(Path::parent).unwrap_or(root);
            write_if_changed(&dst, rewrite_config_paths(&text, base).as_bytes())?;
        }
        None if dst.is_file() => {
            fs::remove_file(&dst).map_err(|e| format!("remove {}: {e}", dst.display()))?;
        }
        None => {}
    }
    Ok(())
}

/// Repository path of a container that is no longer in the snapshot (a whole-file
/// `delete_container`): remembered from an earlier snapshot, else found on disk by its import id
/// (`ctr_<path slug>`).
fn deleted_container_path(state: &CheckState, root: &Path, container_id: &str) -> Option<String> {
    if let Some(p) = state.ctr_paths.get(container_id) {
        return Some(compiler_path(p));
    }
    import::walk_rs_files(root).ok()?.into_iter().find(|rel| {
        let stem = rel.strip_suffix(".rs").unwrap_or(rel);
        format!("ctr_{}", crate::extract::sanitize(stem)) == container_id
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn scratch(name: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("sace-rs-check-{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        fs::canonicalize(&dir).unwrap()
    }

    fn write(root: &Path, rel: &str, text: &str) {
        let p = root.join(rel);
        fs::create_dir_all(p.parent().unwrap()).unwrap();
        fs::write(p, text).unwrap();
    }

    #[test]
    fn path_map_handles_manifest_above_and_below_the_import_root() {
        // Import root == manifest dir.
        let same = PathMap::new(Path::new("/r"), Path::new("/r"));
        assert_eq!(same.to_mirror("src/a.rs").as_deref(), Some("src/a.rs"));
        assert_eq!(same.to_snapshot("src/a.rs"), "src/a.rs");
        // Member-crate import: the workspace manifest is ABOVE the root.
        let member = PathMap::new(Path::new("/ws/crates/a"), Path::new("/ws"));
        assert_eq!(
            member.to_mirror("src/lib.rs").as_deref(),
            Some("crates/a/src/lib.rs")
        );
        assert_eq!(member.to_snapshot("crates/a/src/lib.rs"), "src/lib.rs");
        // Repo-root import, nested standalone workspace BELOW the root.
        let nested = PathMap::new(Path::new("/repo"), Path::new("/repo/tools/agent-context"));
        assert_eq!(
            nested
                .to_mirror("tools/agent-context/src/render.rs")
                .as_deref(),
            Some("src/render.rs")
        );
        assert_eq!(nested.to_mirror("crates/x/src/lib.rs"), None);
        assert_eq!(
            nested.to_mirror("tools/agent-context-other/src/lib.rs"),
            None,
            "prefix match is per path component"
        );
        assert_eq!(
            nested.to_snapshot("src/render.rs"),
            "tools/agent-context/src/render.rs"
        );
        assert_eq!(nested.to_snapshot("/abs/dep.rs"), "/abs/dep.rs");
    }

    #[test]
    fn detects_test_only_code() {
        for yes in [
            "#[cfg(test)]\nmod tests {}",
            "#[cfg(all(test, feature = \"x\"))]\nfn f() {}",
            "#[cfg_attr(test, derive(Debug))]\nstruct S;",
            "#[test]\nfn t() {}",
            "#[tokio::test]\nasync fn t() {}",
            "mod m {\n    #[cfg(test)]\n    fn helper() {}\n}",
        ] {
            assert!(mentions_test_cfg(yes), "{yes}");
        }
        for no in [
            "pub fn test() {}",
            "#[cfg(feature = \"testing\")]\nfn f() {}",
            "fn f() { let latest = 1; }",
            "#[cfg(not(target_os = \"windows\"))]\nfn f() {}",
        ] {
            assert!(!mentions_test_cfg(no), "{no}");
        }
    }

    #[cfg(unix)]
    #[test]
    fn mirror_preserves_exec_bits_and_repairs_stale_copies() {
        use std::os::unix::fs::PermissionsExt;
        let dir = scratch("perms");
        let src = dir.join("scripts/linker");
        write(&dir, "scripts/linker", "#!/bin/sh\nexec cc \"$@\"\n");
        fs::set_permissions(&src, fs::Permissions::from_mode(0o755)).unwrap();
        let dst = dir.join("mirror/scripts/linker");
        assert!(mirror_file(&src, &dst).unwrap());
        let mode = |p: &Path| fs::metadata(p).unwrap().permissions().mode() & 0o777;
        assert_eq!(mode(&dst), 0o755);
        // A stale 0644 copy with identical bytes (an older adapter's scratch dir) is repaired
        // without rewriting the bytes.
        fs::set_permissions(&dst, fs::Permissions::from_mode(0o644)).unwrap();
        assert!(!mirror_file(&src, &dst).unwrap(), "bytes unchanged");
        assert_eq!(mode(&dst), 0o755);
        // Read-only sources stay owner-writable in the mirror (overlays rewrite them in place).
        let ro = dir.join("ro.rs");
        write(&dir, "ro.rs", "fn a() {}\n");
        fs::set_permissions(&ro, fs::Permissions::from_mode(0o444)).unwrap();
        mirror_file(&ro, &dir.join("mirror/ro.rs")).unwrap();
        assert_eq!(mode(&dir.join("mirror/ro.rs")), 0o644);
        write_if_changed(&dir.join("mirror/ro.rs"), b"fn b() {}\n").unwrap();
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn mirror_lists_tracked_target_sources_but_not_build_output() {
        let dir = scratch("mirror-list");
        write(&dir, "Cargo.toml", "[package]\nname = \"x\"\n");
        write(&dir, "src/lib.rs", "pub mod target;\n");
        write(&dir, "src/target/mod.rs", "pub fn native_basis() {}\n");
        write(&dir, "target/debug/junk.rs", "fn junk() {}\n");
        write(
            &dir,
            "target/CACHEDIR.TAG",
            "Signature: 8a477f597d28d172789f06886806bc55\n",
        );
        // Ignored: a big log dir (never mirrored), small generated build inputs (mirrored), and
        // secrets / vendor dirs (never mirrored).
        write(&dir, "traces/big.log", &"x".repeat(2 << 20));
        write(&dir, "generated/data.txt", "hello\n");
        write(&dir, "src/gen.rs", "pub fn generated() {}\n");
        write(&dir, ".env", "SECRET=1\n");
        write(&dir, "node_modules/x.js", "x\n");
        write(&dir, ".cargo/config.toml", "[build]\n");
        write(&dir, "Cargo.lock", "# lock\n");
        write(
            &dir,
            ".gitignore",
            "**/target/\ntraces/\nCargo.lock\ngenerated/\nsrc/gen.rs\n.env\nnode_modules/\n",
        );
        // Outside git: the walk skips only the build-output `target/`.
        let walked = mirror_base_files(&dir);
        assert!(
            walked.contains(&"src/target/mod.rs".to_string()),
            "{walked:?}"
        );
        assert!(
            !walked.iter().any(|f| f.starts_with("target/")),
            "{walked:?}"
        );
        let git = |args: &[&str]| {
            sace_host::command("git")
                .arg("-C")
                .arg(&dir)
                .args(args)
                .output()
                .unwrap()
        };
        if !git(&["init", "-q"]).status.success() {
            return;
        }
        assert!(git(&["add", "-f", "src/target/mod.rs"]).status.success());
        let listed = mirror_base_files(&dir);
        for want in [
            ".cargo/config.toml",
            ".gitignore",
            "Cargo.lock",
            "Cargo.toml",
            "src/lib.rs",
            "src/target/mod.rs",
            "generated/data.txt",
            "src/gen.rs",
        ] {
            assert!(listed.contains(&want.to_string()), "{want} in {listed:?}");
        }
        for never in [".env", "node_modules/x.js"] {
            assert!(
                !listed.contains(&never.to_string()),
                "{never} in {listed:?}"
            );
        }
        assert!(
            !listed.iter().any(|f| f.starts_with("target/")),
            "{listed:?}"
        );
        assert!(
            !listed.iter().any(|f| f.starts_with("traces/")),
            "{listed:?}"
        );
        // A tracked file deleted from the working tree is not mirrored (reading it would fail).
        fs::remove_file(dir.join("src/target/mod.rs")).unwrap();
        assert!(!mirror_base_files(&dir).contains(&"src/target/mod.rs".to_string()));
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn out_of_line_cfg_test_modules_and_their_subtrees_are_test_only() {
        let list: Vec<(String, String)> = [
            ("src/lib.rs", "pub mod a;\npub mod b;\n\n#[cfg(test)]\nmod tests;\n\n#[cfg(test)]\n#[path = \"extra_tests.rs\"]\nmod extra;\n"),
            ("src/tests.rs", "pub mod deep;\n\npub fn t() {}\n"),
            ("src/tests/deep.rs", "pub fn d() {}\n"),
            ("src/extra_tests.rs", "pub fn e() {}\n"),
            ("src/a.rs", "#[cfg(test)]\nmod helpers;\n\npub fn real() {}\n"),
            ("src/a/helpers.rs", "pub fn h() {}\n"),
            ("src/b.rs", "pub fn b() {}\n"),
            ("tests/it/main.rs", "#[cfg(test)]\nmod common;\n"),
            ("tests/it/common.rs", "pub fn c() {}\n"),
        ]
        .iter()
        .map(|(p, t)| (p.to_string(), t.to_string()))
        .collect();
        let snap = import::build_snapshot(&list);
        let got: BTreeSet<String> = test_only_containers(&snap)
            .into_iter()
            .map(|c| snap.containers[&c].path_meta.clone())
            .collect();
        let want: BTreeSet<String> = [
            "src/tests.rs",
            "src/tests/deep.rs",
            "src/extra_tests.rs",
            "src/a/helpers.rs",
            "tests/it/common.rs",
        ]
        .iter()
        .map(ToString::to_string)
        .collect();
        assert_eq!(got, want);
    }

    /// A real crate on disk, imported through the adapter, with a `CheckState` rooted there.
    fn real_crate(name: &str, files: &[(&str, &str)]) -> (PathBuf, Snapshot, CheckState) {
        let dir = scratch(name);
        for (rel, text) in files {
            write(&dir, rel, text);
        }
        let snap = import::import_repo(&dir).unwrap();
        let mut state = CheckState::default();
        state.note_root(&dir);
        (dir, snap, state)
    }

    fn sym_id(snap: &Snapshot, path: &str, name: &str) -> String {
        snap.symbols
            .values()
            .find(|s| s.display_name == name && snap.containers[&s.container_id].path_meta == path)
            .unwrap_or_else(|| panic!("no {name} in {path}"))
            .symbol_id
            .clone()
    }

    /// Stage a signature change the way `write_symbol` does (contract re-derived), and return
    /// the engine's check set for it: the symbol plus everything `impacted` by it.
    fn change_signature(snap: &mut Snapshot, sid: &str, body: &str) -> BTreeSet<String> {
        let sv = snap.symbols.get_mut(sid).unwrap();
        sv.body = body.to_string();
        sv.contract = crate::model::Contract::new("rust", surface_for(body));
        sv.rehash();
        let mut to_check = crate::resolve::impacted(snap, sid);
        to_check.insert(sid.to_string());
        to_check
    }

    const FOO_TWO_ARGS: &str = "pub fn foo(x: u32, y: u32) -> u32 {\n    x + y\n}";

    fn assert_rejects_stale_test(v: &Validation, test_sym: &str) {
        assert!(
            v.all_targets,
            "test targets must be checked: {:?}",
            v.to_json()
        );
        assert!(
            v.diagnostics
                .iter()
                .any(|d| d.symbol_id == test_sym && d.message.contains("E0061")),
            "stale test caller rejected by rustc: {:?}",
            v.diagnostics
        );
    }

    /// Real toolchain: a lib signature change whose only caller sits in a file reached through
    /// an out-of-line `#[cfg(test)] mod tests;` (no `cfg(test)` marker of its own) is checked
    /// with `--all-targets` and rejected.
    #[test]
    fn compiler_diagnostics_select_the_child_when_items_share_a_line() {
        let (dir, snap, mut state) = real_crate(
            "impl-diagnostic",
            &[
                (
                    "Cargo.toml",
                    "[package]\nname = \"impl-diagnostic\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[workspace]\n",
                ),
                (
                    "src/lib.rs",
                    "pub struct Foo;\n\nimpl Foo { pub fn left() {} pub fn right() -> u8 { /* 😀 */ false } }\n",
                ),
            ],
        );
        let id = sym_id(&snap, "src/lib.rs", "right");
        let result = validate_scoped(&mut state, &snap, &only(&id), Engine::Cargo);
        assert!(
            result.diagnostics.iter().any(|diag| {
                diag.symbol_id == id && diag.line == 1 && diag.message.contains("E0308")
            }),
            "{:?}",
            result.diagnostics
        );
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn out_of_line_cfg_test_caller_is_type_checked_by_cargo() {
        out_of_line_case("oolt", Engine::Cargo);
    }

    fn out_of_line_case(name: &str, engine: Engine) {
        let (dir, mut snap, mut state) = real_crate(
            name,
            &[
                (
                    "Cargo.toml",
                    "[package]\nname = \"oolt\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[workspace]\n",
                ),
                (
                    "src/lib.rs",
                    "pub fn foo(x: u32) -> u32 {\n    x\n}\n\n#[cfg(test)]\nmod tests;\n",
                ),
                (
                    "src/tests.rs",
                    "use super::*;\n\n#[test]\nfn t() {\n    assert_eq!(foo(1), 1);\n}\n",
                ),
            ],
        );
        let foo = sym_id(&snap, "src/lib.rs", "foo");
        let t = sym_id(&snap, "src/tests.rs", "t");
        let to_check = change_signature(&mut snap, &foo, FOO_TWO_ARGS);
        assert!(to_check.contains(&t), "{to_check:?}");
        let v = validate_scoped(&mut state, &snap, &to_check, engine);
        assert_rejects_stale_test(&v, &t);
        // Editing the test file itself also checks the test targets.
        let mut only_test = BTreeSet::new();
        only_test.insert(t.clone());
        let v = validate_scoped(&mut state, &snap, &only_test, engine);
        assert!(v.all_targets);
        let _ = fs::remove_dir_all(&dir);
    }

    /// Real toolchain: `tests/api.rs` calls the lib by its crate name (`-` -> `_`); the lib
    /// signature change reaches it through a real edge and is rejected under `--all-targets`.
    #[test]
    fn integration_test_caller_by_crate_name_is_type_checked_by_cargo() {
        let (dir, mut snap, mut state) = real_crate(
            "crate-name",
            &[
                (
                    "Cargo.toml",
                    "[package]\nname = \"crate-name-fixture\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[workspace]\n",
                ),
                ("src/lib.rs", "pub fn foo(x: u32) -> u32 {\n    x\n}\n"),
                (
                    "tests/api.rs",
                    "use crate_name_fixture::foo;\n\n#[test]\nfn t() {\n    assert_eq!(foo(1), 1);\n    assert_eq!(crate_name_fixture::foo(2), 2);\n}\n",
                ),
            ],
        );
        let foo = sym_id(&snap, "src/lib.rs", "foo");
        let t = sym_id(&snap, "tests/api.rs", "t");
        let to_check = change_signature(&mut snap, &foo, FOO_TWO_ARGS);
        assert!(
            to_check.contains(&t),
            "callers(foo) includes the integration test: {to_check:?}"
        );
        let v = validate_scoped(&mut state, &snap, &to_check, Engine::Cargo);
        assert_rejects_stale_test(&v, &t);
        let _ = fs::remove_dir_all(&dir);
    }

    fn git_init(dir: &Path) -> bool {
        let ok = |args: &[&str]| {
            sace_host::command("git")
                .arg("-C")
                .arg(dir)
                .args(args)
                .output()
                .is_ok_and(|o| o.status.success())
        };
        ok(&["init", "-q"]) && ok(&["add", "-A"])
    }

    fn only(sid: &str) -> BTreeSet<String> {
        [sid.to_string()].into_iter().collect()
    }

    /// Real toolchain: a crate that `include_str!`s a gitignored generated file validates.
    #[test]
    fn gitignored_generated_input_is_mirrored_for_include_str() {
        let (dir, snap, mut state) = real_crate(
            "ignored-input",
            &[
                (
                    "Cargo.toml",
                    "[package]\nname = \"ignored-input\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[workspace]\n",
                ),
                (
                    "src/lib.rs",
                    "pub const DATA: &str = include_str!(\"../generated/data.txt\");\n",
                ),
                ("generated/data.txt", "hello\n"),
                (".gitignore", "generated/\n"),
            ],
        );
        if !git_init(&dir) {
            return;
        }
        let data = sym_id(&snap, "src/lib.rs", "DATA");
        let v = validate_scoped(&mut state, &snap, &only(&data), Engine::Cargo);
        assert!(v.diagnostics.is_empty(), "{:?}", v.diagnostics);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn ancestor_cargo_config_is_found_and_its_paths_made_absolute() {
        let root = scratch("ancestor-unit");
        write(&root, ".cargo/config.toml", "[build]\n");
        write(&root, "scripts/macos_linker", "#!/bin/sh\n");
        write(&root, "vendor/dep/Cargo.toml", "[package]\n");
        write(&root, "tools/x/Cargo.toml", "[package]\nname = \"x\"\n");
        let nested = root.join("tools/x");
        assert_eq!(
            ancestor_cargo_config(&root, &nested),
            Some(root.join(".cargo/config.toml"))
        );
        assert_eq!(
            ancestor_cargo_config(&root, &root),
            None,
            "the mirror has its own"
        );
        let text = "[target.aarch64-apple-darwin]\nlinker = \"scripts/macos_linker\"\nrunner = 'cc'\n\
            [target.'cfg(unix)']\nrustflags = [\"-C\", \"link-arg=-Wl,-x\"]\n# don't touch \"missing/path\"\n";
        let out = rewrite_config_paths(text, &root);
        let abs = toml_str(&root.join("scripts/macos_linker").to_string_lossy());
        assert!(out.contains(&format!("linker = {abs}\n")), "{out}");
        assert_eq!(
            out.replace(&abs, "\"scripts/macos_linker\""),
            text,
            "everything else byte-for-byte"
        );
        // A vendored source dir has no `/` but is a directory; `[env]` values are not paths.
        let vendored =
            "[source.vendored-sources]\ndirectory = \"vendor\"\n\n[env]\nDIR = \"vendor\"\n";
        let out = rewrite_config_paths(vendored, &root);
        let vendor_abs = toml_str(&root.join("vendor").to_string_lossy());
        assert_eq!(
            out,
            format!(
                "[source.vendored-sources]\ndirectory = {vendor_abs}\n\n[env]\nDIR = \"vendor\"\n"
            )
        );
        let parent = root.join("scratch-parent");
        sync_ancestor_config(&parent, &root, &nested).unwrap();
        assert!(parent.join(".cargo/config.toml").is_file());
        sync_ancestor_config(&parent, &root, &root).unwrap();
        assert!(
            !parent.join(".cargo/config.toml").exists(),
            "stale config removed"
        );
        let _ = fs::remove_dir_all(&root);
    }

    /// Real toolchain: a nested standalone workspace imported from the repo root sees the repo's
    /// `.cargo/config.toml` (here a `--cfg` the crate refuses to build without).
    #[test]
    fn nested_workspace_inherits_ancestor_cargo_config() {
        if std::env::var_os("RUSTFLAGS").is_some()
            || std::env::var_os("CARGO_BUILD_RUSTFLAGS").is_some()
        {
            return; // an environment RUSTFLAGS outranks every config file
        }
        let (dir, snap, mut state) = real_crate(
            "ancestor-cfg",
            &[
                (
                    ".cargo/config.toml",
                    "[build]\nrustflags = [\"--cfg\", \"sace_ancestor\"]\n",
                ),
                (
                    "tools/x/Cargo.toml",
                    "[package]\nname = \"x\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[workspace]\n\n[lints.rust]\nunexpected_cfgs = \"allow\"\n",
                ),
                (
                    "tools/x/src/lib.rs",
                    "#[cfg(not(sace_ancestor))]\ncompile_error!(\"ancestor cargo config was not applied\");\n\npub fn f() {}\n",
                ),
            ],
        );
        let f = sym_id(&snap, "tools/x/src/lib.rs", "f");
        let v = validate_scoped(&mut state, &snap, &only(&f), Engine::Cargo);
        assert!(v.diagnostics.is_empty(), "{:?}", v.diagnostics);
        assert_eq!(
            v.manifest_dirs,
            vec![dir.join("tools/x").to_string_lossy().into_owned()]
        );
        let _ = fs::remove_dir_all(&dir);
    }

    /// Real toolchain: `delete_container` leaves tombstones whose container is gone. The delete
    /// is routed to its manifest and the file is removed from the mirror, so a dangling
    /// `mod gone;` is rejected (`E0583`) instead of compiling against the copy on disk; deleting
    /// the declaration too is accepted; and the next unrelated check restores the file.
    #[test]
    fn whole_file_delete_is_routed_and_removed_from_the_mirror() {
        // `Engine::Cargo` only: `auto` captures through the adapter binary as `RUSTC_WRAPPER`,
        // which a unit-test harness is not (covered through the real binary instead).
        whole_file_delete_case("delete-file", Engine::Cargo);
    }

    fn whole_file_delete_case(name: &str, engine: Engine) {
        let (dir, snap, mut state) = real_crate(
            name,
            &[
                (
                    "Cargo.toml",
                    "[package]\nname = \"delete-file\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[workspace]\n",
                ),
                ("src/lib.rs", "pub mod gone;\n\npub fn keep() {}\n"),
                ("src/gone.rs", "pub fn g() {}\n"),
            ],
        );
        let keep = sym_id(&snap, "src/lib.rs", "keep");
        let decl = sym_id(&snap, "src/lib.rs", "gone");
        let g = sym_id(&snap, "src/gone.rs", "g");
        let gone_ctr = snap.symbols[&g].container_id.clone();
        let delete_file = |snap: &Snapshot| {
            let mut s = snap.clone();
            s.containers.remove(&gone_ctr);
            s.symbols.get_mut(&g).unwrap().alive = false;
            s
        };
        // A fresh adapter (no memo) finds the deleted container's path on disk.
        let mut fresh = CheckState::default();
        fresh.note_root(&dir);
        assert_eq!(
            deleted_container_path(&fresh, &dir, &gone_ctr).as_deref(),
            Some("src/gone.rs")
        );
        let v = validate_scoped(&mut state, &snap, &only(&keep), engine);
        assert!(v.diagnostics.is_empty(), "{:?}", v.diagnostics);
        let dangling = delete_file(&snap);
        let v = validate_scoped(&mut state, &dangling, &only(&g), engine);
        assert!(
            v.diagnostics
                .iter()
                .any(|d| d.symbol_id == decl && d.message.contains("E0583")),
            "dangling `mod gone;` rejected: {:?}",
            v.diagnostics
        );
        let mut clean = delete_file(&snap);
        clean.symbols.get_mut(&decl).unwrap().alive = false;
        let both: BTreeSet<String> = [g.clone(), decl.clone()].into_iter().collect();
        let v = validate_scoped(&mut state, &clean, &both, engine);
        assert!(v.diagnostics.is_empty(), "{:?}", v.diagnostics);
        let v = validate_scoped(&mut state, &snap, &only(&keep), engine);
        assert!(
            v.diagnostics.is_empty(),
            "file restored in the mirror: {:?}",
            v.diagnostics
        );
        let _ = fs::remove_dir_all(&dir);
    }

    /// Real toolchain: editing a workspace's `members` / `exclude` is picked up by the next
    /// check without restarting the adapter.
    #[test]
    fn workspace_membership_cache_follows_cargo_toml_edits() {
        let (dir, _snap, mut state) = real_crate(
            "membership",
            &[
                (
                    "Cargo.toml",
                    "[workspace]\nmembers = [\"a\", \"b\"]\nresolver = \"2\"\n",
                ),
                (
                    "a/Cargo.toml",
                    "[package]\nname = \"a\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
                ),
                ("a/src/lib.rs", "pub fn a() {}\n"),
                (
                    "b/Cargo.toml",
                    "[package]\nname = \"b\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
                ),
                ("b/src/lib.rs", "pub fn b() {}\n"),
            ],
        );
        let (a, b) = (dir.join("a"), dir.join("b"));
        assert_eq!(workspace_root_of(&mut state.meta, &a).unwrap(), dir);
        assert_eq!(workspace_root_of(&mut state.meta, &b).unwrap(), dir);
        write(
            &dir,
            "Cargo.toml",
            "[workspace]\nmembers = [\"a\"]\nexclude = [\"b\"]\nresolver = \"2\"\n",
        );
        write(
            &dir,
            "b/Cargo.toml",
            "[package]\nname = \"b\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[workspace]\n",
        );
        assert_eq!(
            workspace_root_of(&mut state.meta, &b).unwrap(),
            b,
            "stale membership dropped"
        );
        assert_eq!(workspace_root_of(&mut state.meta, &a).unwrap(), dir);
        let meta = metadata(&mut state.meta, &b).unwrap();
        assert_eq!(
            fs::canonicalize(meta["workspace_root"].as_str().unwrap()).unwrap(),
            b
        );
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn pick_root_falls_back_to_manifest_ancestor_for_new_sace_only_files() {
        let (dir, orig, state) = real_crate(
            "pick_root_new_only",
            &[
                (
                    "Cargo.toml",
                    "[workspace]\nmembers = [\"crates/new_crate\"]\nresolver = \"2\"\n",
                ),
                (
                    "crates/new_crate/Cargo.toml",
                    "[package]\nname = \"new_crate\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
                ),
                ("crates/new_crate/src/lib.rs", "pub fn existing() {}\n"),
            ],
        );
        let mut ctr = orig.containers.values().next().unwrap().clone();
        ctr.container_id = "ctr_new_mod".into();
        ctr.path_meta = "crates/new_crate/src/brand_new.rs".into();
        let mut snap = Snapshot::default();
        snap.containers.insert(ctr.container_id.clone(), ctr);
        assert_eq!(
            pick_root(&state.meta.roots, &snap),
            Some(dir.clone()),
            "snapshot containing only newly created SACE-only files must still locate its Cargo root"
        );
        let _ = fs::remove_dir_all(&dir);
    }
}

#[cfg(test)]
mod budget_tests {
    use super::*;

    #[test]
    fn build_jobs_default_to_a_third_of_the_cores_clamped_to_two_through_six() {
        let jobs = |cores| default_build_jobs(None, None, cores);
        assert_eq!(jobs(1).as_deref(), Some("2"));
        assert_eq!(jobs(8).as_deref(), Some("2"));
        assert_eq!(jobs(15).as_deref(), Some("5"));
        assert_eq!(jobs(64).as_deref(), Some("6"));
        assert_eq!(default_build_jobs(Some(""), None, 15).as_deref(), Some("5"));
    }

    #[test]
    fn sace_cargo_jobs_overrides_the_default_but_never_an_explicit_cargo_build_jobs() {
        assert_eq!(
            default_build_jobs(None, Some("12"), 15).as_deref(),
            Some("12")
        );
        assert_eq!(
            default_build_jobs(None, Some(" 1 "), 15).as_deref(),
            Some("1")
        );
        for junk in ["0", "-2", "many", ""] {
            assert_eq!(
                default_build_jobs(None, Some(junk), 15).as_deref(),
                Some("5"),
                "SACE_CARGO_JOBS={junk:?} is ignored"
            );
        }
        assert_eq!(default_build_jobs(Some("3"), Some("12"), 15), None);
        assert_eq!(default_build_jobs(Some("3"), None, 64), None);
    }

    #[test]
    fn build_niceness_defaults_to_ten_and_zero_disables() {
        assert_eq!(build_niceness(None), Some(10));
        assert_eq!(build_niceness(Some("")), Some(10));
        assert_eq!(build_niceness(Some("x")), Some(10));
        assert_eq!(build_niceness(Some("5")), Some(5));
        assert_eq!(build_niceness(Some("40")), Some(19));
        assert_eq!(build_niceness(Some("0")), None);
        assert_eq!(build_niceness(Some("-5")), None);
    }

    #[test]
    fn niced_command_wraps_only_when_enabled_and_nice_exists() {
        let nice = Path::new(NICE_BIN);
        let plain = niced_command("cargo", None, nice);
        assert_eq!(plain.get_program(), "cargo");
        assert_eq!(plain.get_args().count(), 0);
        let missing = niced_command("cargo", Some(10), Path::new("/nonexistent/nice"));
        assert_eq!(missing.get_program(), "cargo", "absent nice is skipped");
        if cfg!(unix) && nice.is_file() {
            let wrapped = niced_command("cargo", Some(10), nice);
            assert_eq!(wrapped.get_program(), nice.as_os_str());
            let args: Vec<_> = wrapped.get_args().collect();
            assert_eq!(args, ["-n", "10", "cargo"]);
        }
    }

    #[test]
    fn niced_child_keeps_exit_code_output_and_runs_at_lower_priority() {
        let nice = Path::new(NICE_BIN);
        if !(cfg!(unix) && nice.is_file()) {
            return;
        }
        let out = niced_command("sh", Some(10), nice)
            .args(["-c", "echo out; echo err >&2; exit 3"])
            .stdin(Stdio::null())
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(3));
        assert_eq!(String::from_utf8_lossy(&out.stdout), "out\n");
        assert_eq!(String::from_utf8_lossy(&out.stderr), "err\n");
        // The niceness `ps` reports for the shell it runs in (`nice` without a utility is not
        // portable: macOS prints its usage).
        let level = |cmd: &mut Command| -> i64 {
            let o = cmd
                .args(["-c", "ps -o nice= -p $$"])
                .stdin(Stdio::null())
                .output()
                .unwrap();
            String::from_utf8_lossy(&o.stdout).trim().parse().unwrap()
        };
        let base = level(&mut sace_host::command("sh"));
        let lowered = level(&mut niced_command("sh", Some(7), nice));
        // The kernel clamps at its maximum niceness (19 on Linux, 20 on macOS).
        assert!(
            lowered == base + 7 || (base + 7 >= 19 && lowered >= 19),
            "the child inherits the niceness: {lowered}, parent {base}"
        );
    }
}

#[cfg(test)]
mod scope_tests {
    use super::*;

    fn write(root: &Path, rel: &str, text: &str) {
        let p = root.join(rel);
        fs::create_dir_all(p.parent().unwrap()).unwrap();
        fs::write(p, text).unwrap();
    }

    fn set(names: &[&str]) -> BTreeSet<String> {
        names.iter().map(|n| (*n).to_string()).collect()
    }

    fn package(name: &str, deps: &str) -> String {
        format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n{deps}")
    }

    /// `base` <- `mid` (renamed dependency `basis`) <- `leaf`; `tool` dev-depends on `base`;
    /// `other` is independent.
    fn workspace(name: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("sace_rs_scope_{name}_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        write(
            &dir,
            "Cargo.toml",
            "[workspace]\nmembers = [\"crates/*\"]\nresolver = \"2\"\n",
        );
        write(&dir, "crates/base/Cargo.toml", &package("base", ""));
        write(
            &dir,
            "crates/base/src/lib.rs",
            "pub fn base() -> u32 {\n    1\n}\n",
        );
        write(
            &dir,
            "crates/mid/Cargo.toml",
            &package(
                "mid",
                "[dependencies]\nbasis = { package = \"base\", path = \"../base\" }\n",
            ),
        );
        write(
            &dir,
            "crates/mid/src/lib.rs",
            "pub fn mid() -> u32 {\n    basis::base() + 1\n}\n",
        );
        write(
            &dir,
            "crates/leaf/Cargo.toml",
            &package("leaf", "[dependencies]\nmid = { path = \"../mid\" }\n"),
        );
        write(
            &dir,
            "crates/leaf/src/lib.rs",
            "pub fn leaf() -> u32 {\n    mid::mid() + 1\n}\n",
        );
        write(
            &dir,
            "crates/tool/Cargo.toml",
            &package(
                "tool",
                "[dev-dependencies]\nbase = { path = \"../base\" }\n",
            ),
        );
        write(&dir, "crates/tool/src/lib.rs", "pub fn tool() {}\n");
        write(&dir, "crates/other/Cargo.toml", &package("other", ""));
        write(&dir, "crates/other/src/lib.rs", "pub fn other() {}\n");
        dir
    }

    fn state_for(dir: &Path) -> CheckState {
        let mut state = CheckState::default();
        state.note_root(dir);
        state
    }

    /// A SACE-only file as the router materializes it (#188): one `text` container holding one
    /// live `verbatim_file` symbol. Re-adding a path replaces its text.
    fn add_input(snap: &mut Snapshot, path: &str, text: &str) {
        let cid = format!("ctr_input_{path}");
        let sid = format!("{cid}::validation_input");
        let mut ctr = snap.containers.values().next().unwrap().clone();
        ctr.container_id = cid.clone();
        ctr.path_meta = path.into();
        ctr.language = "text".into();
        ctr.kind = "validation_input".into();
        ctr.members = vec![sid.clone()];
        ctr.external_imports.clear();
        ctr.dep_order.clear();
        ctr.rehash();
        let mut sv = snap.symbols.values().next().unwrap().clone();
        sv.symbol_id = sid.clone();
        sv.container_id = cid.clone();
        sv.language = "text".into();
        sv.kind = "verbatim_file".into();
        sv.body = text.into();
        sv.refs.clear();
        sv.parent_id = None;
        sv.alive = true;
        sv.sym_ver = 1;
        sv.rehash();
        snap.containers.insert(cid, ctr);
        snap.symbols.insert(sid, sv);
    }

    /// #191: rust-analyzer is unsuitable only for a compile-time input that differs from its
    /// on-disk view (SACE-only, edited, or outside the mirror); identical inputs, Rust sources and
    /// build configuration never disable it.
    #[test]
    fn rust_analyzer_is_bypassed_only_for_inputs_that_differ_from_disk() {
        let dir = std::env::temp_dir().join(format!(
            "sace-rs-ra-inputs-{}-{:?}",
            std::process::id(),
            std::thread::current().id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(dir.join("assets")).unwrap();
        fs::write(dir.join("assets/banner.txt"), "hello\n").unwrap();
        let projection = |path: &str, text: &str| {
            (
                path.to_string(),
                Projection {
                    path: path.to_string(),
                    text: text.to_string(),
                    map: Vec::new(),
                },
            )
        };
        let paths = PathMap::new(&dir, &dir);
        let mut projections: BTreeMap<String, Projection> = [
            projection("src/lib.rs", "pub fn edited() {}\n"),
            projection("Cargo.toml", "[package]\nname = \"edited\"\n"),
            projection("assets/banner.txt", "hello\n"),
        ]
        .into_iter()
        .collect();
        assert_eq!(stale_compile_time_input(&projections, &paths, &dir), None);
        projections.extend([projection("assets/banner.txt", "edited\n")]);
        assert_eq!(
            stale_compile_time_input(&projections, &paths, &dir).as_deref(),
            Some("assets/banner.txt")
        );
        projections.extend([
            projection("assets/banner.txt", "hello\n"),
            projection("assets/sace_only.txt", "new\n"),
        ]);
        assert_eq!(
            stale_compile_time_input(&projections, &paths, &dir).as_deref(),
            Some("assets/sace_only.txt")
        );
        let nested = PathMap::new(&dir, &dir.join("crates/a"));
        let outside: BTreeMap<String, Projection> = [projection("assets/banner.txt", "hello\n")]
            .into_iter()
            .collect();
        assert_eq!(
            stale_compile_time_input(&outside, &nested, &dir).as_deref(),
            Some("assets/banner.txt"),
            "an input outside the mirror is never trusted"
        );
        let _ = fs::remove_dir_all(&dir);
    }

    /// Real toolchain (#188): `include_str!` and `include_bytes!(concat!(env!("CARGO_MANIFEST_DIR"),
    /// ..))` targets that exist ONLY in the snapshot validate under Cargo; an edit of the asset is
    /// what rustc sees; a missing asset fails closed; and an asset never widens `-p leaf` to
    /// `--workspace`.
    #[test]
    fn sace_only_include_targets_are_materialized_and_keep_package_scoping() {
        if std::env::var("SACE_RS_SCOPE").is_ok_and(|v| v.trim() == "0") {
            return;
        }
        let dir = workspace("include");
        let mut snap = import::import_repo(&dir).unwrap();
        let mut state = state_for(&dir);
        let leaf = sym(&snap, "crates/leaf/src/lib.rs", "leaf");
        let to_check = edit(
            &mut snap,
            &leaf,
            "pub fn leaf() -> u32 {\n    let banner: &str = include_str!(\"../assets/banner.txt\");\n    let info: &[u8; 4] =\n        include_bytes!(concat!(env!(\"CARGO_MANIFEST_DIR\"), \"/assets/info.txt\"));\n    mid::mid() + banner.len() as u32 + u32::from(info[0])\n}",
        );
        assert_eq!(
            crate::includes::referenced_paths(&snap, Some(&dir)),
            set(&[
                "crates/leaf/assets/banner.txt",
                "crates/leaf/assets/info.txt"
            ])
        );
        assert!(!dir.join("crates/leaf/assets").exists(), "SACE-only assets");

        let v = validate_scoped(&mut state, &snap, &to_check, Engine::Cargo);
        assert!(
            !v.diagnostics.is_empty(),
            "an include target missing everywhere fails closed"
        );

        add_input(&mut snap, "crates/leaf/assets/banner.txt", "hello\n");
        add_input(&mut snap, "crates/leaf/assets/info.txt", "abcd");
        let v = validate_scoped(&mut state, &snap, &to_check, Engine::Cargo);
        assert!(v.diagnostics.is_empty(), "{:?}", v.diagnostics);
        assert_eq!(
            v.packages,
            Some(vec!["leaf".to_string()]),
            "an asset never widens the check: {:?}",
            v.to_json()
        );

        // The edited asset is what rustc reads: 5 bytes no longer fit `&[u8; 4]`. (Direct-rustc
        // capture / replay is covered by `tests/scope_e2e.rs`, where the binary is its own
        // `RUSTC_WRAPPER`.)
        add_input(&mut snap, "crates/leaf/assets/info.txt", "abcde");
        let v = validate_scoped(&mut state, &snap, &to_check, Engine::Cargo);
        assert!(
            v.diagnostics.iter().any(|d| d.message.contains("E0308")),
            "the edited asset must be checked: {:?}",
            v.diagnostics
        );
        add_input(&mut snap, "crates/leaf/assets/info.txt", "wxyz");
        let v = validate_scoped(&mut state, &snap, &to_check, Engine::Cargo);
        assert!(v.diagnostics.is_empty(), "{:?}", v.diagnostics);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn affected_subgraph_is_the_touched_packages_plus_reverse_dependents() {
        let dir = workspace("graph");
        let dir = fs::canonicalize(&dir).unwrap();
        let mut state = state_for(&dir);
        let meta = metadata(&mut state.meta, &dir).unwrap();
        let members = PackageScope::workspace_members(&meta, &dir).unwrap();
        assert_eq!(members.len(), 5);
        let dirs: Vec<_> = members
            .iter()
            .map(|m| (m.dir.clone(), m.name.clone()))
            .collect();
        let affected = |paths: &[&str]| PackageScope::affected(&dirs, &members, &set(paths), false);
        assert_eq!(affected(&["crates/leaf/src/lib.rs"]), Some(set(&["leaf"])));
        assert_eq!(
            affected(&["crates/mid/src/lib.rs"]),
            Some(set(&["leaf", "mid"])),
            "a renamed path dependency is still an edge"
        );
        assert_eq!(
            affected(&["crates/base/src/lib.rs"]),
            Some(set(&["base", "leaf", "mid", "tool"])),
            "dev-dependents are checked too"
        );
        assert_eq!(
            affected(&["crates/leaf/src/lib.rs", "crates/other/src/lib.rs"]),
            Some(set(&["leaf", "other"]))
        );
        for unscoped in [
            &["Cargo.toml"][..],
            &["Cargo.lock"],
            &["crates/mid/Cargo.toml"],
            &[".cargo/config.toml"],
            &["crates/leaf/src/lib.rs", "stray/x.rs"],
            &[],
        ] {
            assert_eq!(
                affected(unscoped),
                None,
                "{unscoped:?} checks the workspace"
            );
            assert_eq!(
                PackageScope::affected(&dirs, &members, &set(unscoped), true),
                None
            );
        }

        // A new edge on disk (other -> leaf) refreshes the cached package graph.
        write(
            &dir,
            "crates/other/Cargo.toml",
            &package("other", "[dependencies]\nleaf = { path = \"../leaf\" }\n"),
        );
        let meta = metadata(&mut state.meta, &dir).unwrap();
        let members = PackageScope::workspace_members(&meta, &dir).unwrap();
        assert_eq!(
            PackageScope::affected(&dirs, &members, &set(&["crates/leaf/src/lib.rs"]), false),
            Some(set(&["leaf", "other"]))
        );
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn scoped_fingerprint_tracks_files_outside_the_selection_only() {
        let projections = |mid: &str, leaf: &str| -> BTreeMap<String, Projection> {
            [
                ("crates/mid/src/lib.rs", mid),
                ("crates/leaf/src/lib.rs", leaf),
            ]
            .into_iter()
            .map(|(path, text)| {
                (
                    path.to_string(),
                    Projection {
                        path: path.to_string(),
                        text: text.to_string(),
                        map: Vec::new(),
                    },
                )
            })
            .collect()
        };
        let mirror = Mirror {
            scratch: std::env::temp_dir().join("sace_rs_scope_fp_absent"),
            paths: PathMap::default(),
            workspace_mode: true,
            layout: None,
            external: BTreeSet::new(),
            scope: Some(PackageScope {
                selected: vec!["leaf".into()],
                members: vec![
                    ("crates/leaf".into(), "leaf".into()),
                    ("crates/mid".into(), "mid".into()),
                ],
            }),
        };
        let (ctr, deleted) = (BTreeMap::new(), BTreeSet::new());
        let fp = |p: &BTreeMap<String, Projection>, m: &Mirror| {
            let ctx = Ctx {
                root: PathBuf::new(),
                manifest_dir: PathBuf::new(),
                scratch_parent: PathBuf::new(),
                target_dir: PathBuf::new(),
                projections: p,
                ctr_of_path: &ctr,
                deleted: &deleted,
                all_targets: false,
                touched: None,
                hints: ValidateHints::default(),
            };
            scoped_fingerprint(m, &ctx, &[], &BTreeSet::new())
        };
        let base = fp(&projections("mid v1", "leaf v1"), &mirror);
        assert_eq!(
            base,
            fp(&projections("mid v1", "leaf v2"), &mirror),
            "edits inside the selection are what replay checks"
        );
        assert_ne!(
            base,
            fp(&projections("mid v2", "leaf v1"), &mirror),
            "an unselected dependency's edit forces a re-capture"
        );
        let unscoped = Mirror {
            scope: None,
            ..mirror
        };
        assert_eq!(
            fp(&projections("mid v1", "leaf v1"), &unscoped),
            fp(&projections("mid v2", "leaf v2"), &unscoped),
            "--workspace replays every member from source"
        );
    }

    fn sym(snap: &Snapshot, path: &str, name: &str) -> String {
        snap.symbols
            .values()
            .find(|s| s.display_name == name && snap.containers[&s.container_id].path_meta == path)
            .map(|s| s.symbol_id.clone())
            .unwrap()
    }

    fn edit(snap: &mut Snapshot, sid: &str, body: &str) -> BTreeSet<String> {
        let sv = snap.symbols.get_mut(sid).unwrap();
        sv.body = body.to_string();
        sv.contract = crate::model::Contract::new("rust", surface_for(body));
        sv.rehash();
        set(&[sid])
    }

    #[test]
    fn certified_body_edits_check_only_explicit_packages() {
        if std::env::var("SACE_RS_SCOPE").is_ok_and(|v| v.trim() == "0") {
            return;
        }
        let dir = workspace("direct");
        let mut snap = import::import_repo(&dir).unwrap();
        let mut state = state_for(&dir);
        let base = sym(&snap, "crates/base/src/lib.rs", "base");
        let mid = sym(&snap, "crates/mid/src/lib.rs", "mid");
        let to_check = edit(&mut snap, &base, "pub fn base() -> u32 { 2 }");
        let hints = ValidateHints {
            direct_packages_only: true,
            advisory: false,
        };
        let direct = validate_scoped_with_hints(&mut state, &snap, &to_check, Engine::Cargo, hints);
        assert!(direct.diagnostics.is_empty(), "{:?}", direct.to_json());
        assert_eq!(direct.to_json()["packages"], json!(["base"]));
        let explicit = validate_scoped_with_hints(
            &mut state,
            &snap,
            &set(&[&base, &mid]),
            Engine::Cargo,
            hints,
        );
        assert!(explicit.diagnostics.is_empty(), "{:?}", explicit.to_json());
        assert_eq!(explicit.to_json()["packages"], json!(["base", "mid"]));

        let fallback = validate_scoped(&mut state, &snap, &to_check, Engine::Cargo);
        assert!(fallback.diagnostics.is_empty(), "{:?}", fallback.to_json());
        assert_eq!(
            fallback.to_json()["packages"],
            json!(["base", "leaf", "mid", "tool"])
        );
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn direct_only_fails_closed_for_build_scripts_proc_macros_and_non_rust_inputs() {
        if std::env::var("SACE_RS_SCOPE").is_ok_and(|v| v.trim() == "0") {
            return;
        }
        // 1. Package graph checks: proc-macro crate and custom-build targets expand to reverse
        // dependents even when `direct_only == true`.
        let members = vec![
            ("crates/macro_crate".to_string(), "macro_crate".to_string()),
            ("crates/gen".to_string(), "gen".to_string()),
            ("crates/app".to_string(), "app".to_string()),
            ("crates/other".to_string(), "other".to_string()),
        ];
        let graph = vec![
            Member {
                name: "macro_crate".into(),
                dir: "crates/macro_crate".into(),
                deps: BTreeSet::new(),
                is_proc_macro: true,
                build_scripts: BTreeSet::new(),
            },
            Member {
                name: "gen".into(),
                dir: "crates/gen".into(),
                deps: BTreeSet::new(),
                is_proc_macro: false,
                build_scripts: set(&["crates/gen/custom_build.rs"]),
            },
            Member {
                name: "app".into(),
                dir: "crates/app".into(),
                deps: set(&["macro_crate", "gen"]),
                is_proc_macro: false,
                build_scripts: BTreeSet::new(),
            },
            Member {
                name: "other".into(),
                dir: "crates/other".into(),
                deps: BTreeSet::new(),
                is_proc_macro: false,
                build_scripts: BTreeSet::new(),
            },
        ];
        assert_eq!(
            PackageScope::affected(
                &members,
                &graph,
                &set(&["crates/macro_crate/src/lib.rs"]),
                true
            ),
            Some(set(&["app", "macro_crate"])),
            "proc-macro crate must always expand to reverse dependents"
        );
        assert_eq!(
            PackageScope::affected(
                &members,
                &graph,
                &set(&["crates/gen/custom_build.rs"]),
                true
            ),
            Some(set(&["app", "gen"])),
            "custom-build target must expand to reverse dependents"
        );
        assert_eq!(
            PackageScope::affected(
                &members,
                &graph,
                &set(&["crates/gen/build_helper.rs"]),
                true
            ),
            Some(set(&["app", "gen"])),
            "non-src helper in a crate with a build script must expand to reverse dependents"
        );
        assert_eq!(
            PackageScope::affected(&members, &graph, &set(&["crates/gen/src/lib.rs"]), true),
            Some(set(&["gen"])),
            "regular src/ file inside a crate with a build script keeps direct-only"
        );

        // 2. Real workspace with non-`.rs` compile-time input in `projections`: `direct_packages_only`
        // must fail closed to reverse dependents of `base`.
        let dir = workspace("direct_non_rs");
        let mut snap = import::import_repo(&dir).unwrap();
        let mut state = state_for(&dir);
        let base = sym(&snap, "crates/base/src/lib.rs", "base");
        let to_check = edit(&mut snap, &base, "pub fn base() -> u32 { 3 }");
        add_input(&mut snap, "crates/base/assets/data.txt", "abc");
        let v = validate_scoped_with_hints(
            &mut state,
            &snap,
            &to_check,
            Engine::Cargo,
            ValidateHints {
                direct_packages_only: true,
                advisory: false,
            },
        );
        assert!(v.diagnostics.is_empty(), "{:?}", v.to_json());
        assert_eq!(
            v.to_json()["packages"],
            json!(["base", "leaf", "mid", "tool"]),
            "non-`.rs` compile-time projection must disable direct-only narrowing"
        );
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn direct_only_symbol_guardrails_reject_contract_blind_spots() {
        let dir = workspace("direct_ast");
        write(
            &dir,
            "crates/base/src/lib.rs",
            concat!(
                "pub fn plain() -> u32 { 1 }\n",
                "pub const fn cfn() -> u32 { 1 }\n",
                "pub async fn afn() -> u32 { 1 }\n",
                "pub fn rpit() -> impl Copy { 1u32 }\n",
                "pub fn nested_rpit() -> Option<impl Copy> { Some(1u32) }\n",
                "pub const LIMIT: usize = 4;\n",
                "pub mod inline_mod { pub fn inner() -> u32 { 1 } }\n",
                "pub struct S;\n",
                "impl S { pub fn method(&self) -> u32 { 1 } }\n",
                "pub trait Tr { fn default_m(&self) -> u32 { 1 } }\n",
            ),
        );
        let snap = import::import_repo(&dir).unwrap();
        let is_safe = |name: &str| {
            let sid = sym(&snap, "crates/base/src/lib.rs", name);
            is_direct_only_safe_rust_symbol(&snap, &snap.symbols[&sid])
        };
        assert!(
            is_safe("plain"),
            "plain fn body edit is safe for direct-only"
        );
        assert!(
            is_safe("method"),
            "plain inherent impl method body edit is safe for direct-only"
        );
        for unsafe_sym in [
            "cfn",
            "afn",
            "rpit",
            "nested_rpit",
            "LIMIT",
            "inline_mod",
            "Tr",
        ] {
            assert!(
                !is_safe(unsafe_sym),
                "{unsafe_sym} must fail closed (cannot use direct-only narrowing)"
            );
        }
        // A child method whose parent is a `trait` (not an `impl`) must also fail closed.
        let mut trait_child = snap.symbols[&sym(&snap, "crates/base/src/lib.rs", "method")].clone();
        trait_child.parent_id = Some(sym(&snap, "crates/base/src/lib.rs", "Tr"));
        assert!(
            !is_direct_only_safe_rust_symbol(&snap, &trait_child),
            "trait default method must fail closed"
        );
        // A `#[proc_macro]` function must fail closed even in a non-proc-macro test snapshot.
        let mut pm_fn = snap.symbols[&sym(&snap, "crates/base/src/lib.rs", "plain")].clone();
        pm_fn.body = "#[proc_macro]\npub fn pm(ts: u32) -> u32 { ts }".into();
        assert!(
            !is_direct_only_safe_rust_symbol(&snap, &pm_fn),
            "#[proc_macro] function must fail closed"
        );
        let _ = fs::remove_dir_all(&dir);
    }

    /// #281: an ADVISORY check of a crate-private edit (a private `async fn`, a private
    /// `struct`) checks only its own crate; the same edit's commit-time check and an advisory
    /// `pub` signature change still check every reverse dependent.
    #[test]
    fn advisory_private_edits_check_only_their_own_crate() {
        if std::env::var("SACE_RS_SCOPE").is_ok_and(|v| v.trim() == "0") {
            return;
        }
        let dir = workspace("private");
        let lib = "crates/base/src/lib.rs";
        write(
            &dir,
            lib,
            "pub fn base() -> u32 {\n    1\n}\n\nasync fn helper() -> u32 {\n    1\n}\n\n\
             struct Inner {\n    v: u32,\n}\n\npub struct S;\n\ntrait Tr {\n    fn m(&self);\n}\n\n\
             impl Tr for S {\n    fn m(&self) {}\n}\n\nimpl S {\n    pub(crate) fn own(&self) {}\n}\n",
        );
        let mut snap = import::import_repo(&dir).unwrap();
        let mut state = state_for(&dir);
        let advisory = ValidateHints {
            direct_packages_only: false,
            advisory: true,
        };
        let downstream = json!(["base", "leaf", "mid", "tool"]);

        let helper = sym(&snap, lib, "helper");
        let to_check = edit(&mut snap, &helper, "async fn helper() -> u64 {\n    2\n}");
        let v = validate_scoped_with_hints(&mut state, &snap, &to_check, Engine::Cargo, advisory);
        assert!(v.diagnostics.is_empty(), "{:?}", v.to_json());
        assert_eq!(v.to_json()["packages"], json!(["base"]), "private async fn");

        let inner = sym(&snap, lib, "Inner");
        let to_check = edit(&mut snap, &inner, "struct Inner {\n    v: u64,\n}");
        let v = validate_scoped_with_hints(&mut state, &snap, &to_check, Engine::Cargo, advisory);
        assert!(v.diagnostics.is_empty(), "{:?}", v.to_json());
        assert_eq!(v.to_json()["packages"], json!(["base"]), "private struct");

        // `commit` repeats the check without `advisory`: the reverse dependents stay checked.
        let full = validate_scoped(&mut state, &snap, &to_check, Engine::Cargo);
        assert!(full.diagnostics.is_empty(), "{:?}", full.to_json());
        assert_eq!(full.to_json()["packages"], downstream);

        // A `pub` signature change is visible downstream even in an advisory check.
        let base = sym(&snap, lib, "base");
        let to_check = edit(&mut snap, &base, "pub fn base(x: u32) -> u32 {\n    x\n}");
        let v = validate_scoped_with_hints(&mut state, &snap, &to_check, Engine::Cargo, advisory);
        assert_eq!(v.to_json()["packages"], downstream);
        assert!(
            v.diagnostics.iter().any(|d| d.message.contains("E0061")),
            "the reverse dependent's stale call is still checked: {:?}",
            v.diagnostics
        );

        // Visible through a trait or by kind: never crate-private.
        let own = &snap.symbols[&sym(&snap, lib, "own")];
        assert!(
            is_crate_private_rust_symbol(&snap, own),
            "pub(crate) inherent method"
        );
        assert!(
            snap.symbols
                .values()
                .filter(|sv| sv.display_name == "m")
                .all(|sv| !is_crate_private_rust_symbol(&snap, sv)),
            "trait and trait-impl members are public through the trait"
        );
        let mut exported = snap.symbols[&helper].clone();
        exported.body = "#[no_mangle]\nfn helper() -> u32 { 2 }".into();
        assert!(!is_crate_private_rust_symbol(&snap, &exported));
        let mut constant = snap.symbols[&helper].clone();
        constant.kind = "const".into();
        assert!(!is_crate_private_rust_symbol(&snap, &constant));
        assert!(!is_crate_private_rust_symbol(&snap, &snap.symbols[&base]));
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn package_scope_drops_direct_hint_for_deleted_and_external_inputs() {
        if std::env::var("SACE_RS_SCOPE").is_ok_and(|v| v.trim() == "0") {
            return;
        }
        let dir = workspace("scope_fallback");
        let dir = fs::canonicalize(&dir).unwrap();
        let mut state = state_for(&dir);
        let mut mirror = Mirror {
            scratch: dir.clone(),
            paths: PathMap::default(),
            workspace_mode: true,
            scope: None,
            layout: Some(dir.clone()),
            external: set(&["outside"]),
        };
        let outside = "outside/src/lib.rs";
        let touched = set(&["crates/base/src/lib.rs"]);
        let projections = BTreeMap::from([(
            outside.to_owned(),
            Projection {
                path: outside.into(),
                text: "pub fn outside() {}".into(),
                map: Vec::new(),
            },
        )]);
        let deleted = set(&["crates/base/src/gone.rs"]);
        let ctx = Ctx {
            root: dir.clone(),
            manifest_dir: dir.clone(),
            scratch_parent: PathBuf::new(),
            target_dir: PathBuf::new(),
            projections: &projections,
            ctr_of_path: &BTreeMap::new(),
            deleted: &deleted,
            all_targets: false,
            touched: Some(&touched),
            hints: ValidateHints {
                direct_packages_only: true,
                advisory: false,
            },
        };
        assert!(PackageScope::for_check(&mut state, &ctx, &mirror).is_none());
        mirror.external.clear();
        let scope = PackageScope::for_check(&mut state, &ctx, &mirror).unwrap();
        assert_eq!(scope.selected, ["base", "leaf", "mid", "tool"]);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn target_cache_uses_the_same_directory_for_manifest_aliases() {
        let dir = workspace("target_alias");
        let canonical = fs::canonicalize(&dir).unwrap();
        let state = CheckState::default();
        let target = target_dir_for(&state, &dir);
        assert_eq!(target, target_dir_for(&state, &canonical));
        assert_eq!(target, target_dir_for(&state, &dir.join("crates/..")));
        assert_ne!(target, target_dir_for(&state, &dir.join("crates/base")));
        let existing_key = sha256_hex(cache_path(&canonical).as_bytes());
        assert!(target.ends_with(&existing_key[..16]));
        let _ = fs::remove_dir_all(&dir);
    }

    /// #284: Windows verbatim (`\\?\C:\…`), lower-case-drive and ordinary spellings of one
    /// directory normalize to one cache spelling, canonicalized first; aliases of a real
    /// directory share one cache key.
    #[test]
    fn cache_keys_normalize_after_canonicalize() {
        for spelling in [
            r"\\?\C:\repo\crates\a",
            "C:/repo/crates/a",
            r"c:\repo\crates\a",
        ] {
            assert_eq!(
                normalize_cache_path(spelling, true),
                "C:/repo/crates/a",
                "{spelling}"
            );
        }
        assert_eq!(
            normalize_cache_path(r"\\?\UNC\server\share\x", true),
            "//server/share/x"
        );
        assert_eq!(normalize_cache_path("/repo/a", false), "/repo/a");

        let dir = workspace("cache_key");
        let canonical = fs::canonicalize(&dir).unwrap();
        assert_eq!(cache_path_key(&dir), cache_path(&canonical));
        assert_eq!(
            cache_path_key(&dir.join("crates/..")),
            cache_path(&canonical)
        );
        assert_eq!(
            manifest_cache_key(&dir.join("crates/..")),
            manifest_cache_key(&canonical)
        );
        #[cfg(unix)]
        {
            let link = dir.with_extension("alias");
            let _ = fs::remove_file(&link);
            std::os::unix::fs::symlink(&canonical, &link).unwrap();
            assert_eq!(manifest_cache_key(&link), manifest_cache_key(&dir));
            let _ = fs::remove_file(&link);
        }
        let missing = dir.join("not/yet/created");
        assert_eq!(cache_path_key(&missing), cache_path(&missing));
        let _ = fs::remove_dir_all(&dir);
    }

    /// #284: a warm mirror re-sync leaves unchanged files' mtimes alone (cargo keeps their
    /// fingerprints fresh), while a changed file's mtime ALWAYS ends strictly past its previous
    /// mtime and the last cargo start, even when the clock (or a coarse filesystem) would not
    /// advance it: otherwise cargo replays the old content's verdict.
    #[test]
    fn capture_keeps_a_warm_cargo_mirror_fresh() {
        let dir = workspace("warm_fresh");
        let path = dir.join("crates/base/src/lib.rs");
        let modified = |p: &Path| fs::metadata(p).unwrap().modified().unwrap();
        let old = UNIX_EPOCH + Duration::from_secs(1_600_000_000);
        assert!(set_mtime(&path, old));

        // Unchanged bytes: no write, no new mtime.
        let same = fs::read(&path).unwrap();
        assert!(!write_if_changed(&path, &same).unwrap());
        assert_eq!(
            modified(&path),
            old,
            "an unchanged mirror file keeps its mtime"
        );

        // A previous mtime the clock has not reached yet (coarse granularity, a clock step).
        let ahead = wall_now() + Duration::from_hours(1);
        assert!(set_mtime(&path, ahead));
        assert!(write_if_changed(&path, b"pub fn base() -> u32 {\n    2\n}\n").unwrap());
        assert!(
            modified(&path) > ahead,
            "a changed file must advance past its previous mtime"
        );

        // A watermark (the last cargo start) at or past the new mtime.
        let fresh = dir.join("crates/base/src/fresh.rs");
        fs::write(&fresh, "pub fn f() {}\n").unwrap();
        let watermark = modified(&fresh) + Duration::from_hours(2);
        advance_mtime_past(&fresh, None, watermark);
        assert!(modified(&fresh) > watermark, "must land past the watermark");
        let settled = modified(&fresh);
        advance_mtime_past(&fresh, None, watermark);
        assert_eq!(modified(&fresh), settled, "already past: left alone");

        // A capture's touch of a selected overlay file advances it too.
        let base = "crates/base/src/lib.rs";
        let projections = BTreeMap::from([(
            base.to_owned(),
            Projection {
                path: base.into(),
                text: fs::read_to_string(&path).unwrap(),
                map: Vec::new(),
            },
        )]);
        let mirror = Mirror {
            scratch: fs::canonicalize(&dir).unwrap(),
            paths: PathMap::default(),
            workspace_mode: true,
            scope: None,
            layout: None,
            external: BTreeSet::new(),
        };
        let before_touch = modified(&path);
        touch_overlay(&mirror, &projections, None);
        assert!(
            modified(&path) > before_touch,
            "a capture touch never leaves an overlay file's mtime behind"
        );
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn recapture_keeps_unselected_dependencies_fresh_in_the_same_mirror() {
        use std::time::SystemTime;

        let dir = workspace("target_warm");
        let base = "crates/base/src/lib.rs";
        let mid = "crates/mid/src/lib.rs";
        let projections = [base, mid]
            .into_iter()
            .map(|path| {
                (
                    path.to_owned(),
                    Projection {
                        path: path.into(),
                        text: fs::read_to_string(dir.join(path)).unwrap(),
                        map: Vec::new(),
                    },
                )
            })
            .collect();
        let old_time = SystemTime::UNIX_EPOCH + Duration::from_secs(1_600_000_000);
        for path in [base, mid] {
            fs::File::options()
                .write(true)
                .open(dir.join(path))
                .unwrap()
                .set_modified(old_time)
                .unwrap();
        }
        let mirror = Mirror {
            scratch: fs::canonicalize(&dir).unwrap(),
            paths: PathMap::default(),
            workspace_mode: true,
            scope: Some(PackageScope {
                selected: vec!["mid".into()],
                members: vec![
                    ("crates/base".into(), "base".into()),
                    ("crates/mid".into(), "mid".into()),
                ],
            }),
            layout: None,
            external: BTreeSet::new(),
        };
        let ctx = Ctx {
            root: dir.clone(),
            manifest_dir: dir.clone(),
            scratch_parent: PathBuf::new(),
            target_dir: dir.clone(),
            projections: &projections,
            ctr_of_path: &BTreeMap::new(),
            deleted: &BTreeSet::new(),
            all_targets: false,
            touched: None,
            hints: ValidateHints::default(),
        };
        // On Windows the old marker may use an ordinary drive path while the live mirror
        // comes from canonicalize (a verbatim drive path).
        fs::write(dir.join(LAST_MIRROR_MARKER), cache_path(&dir)).unwrap();
        let modified = |path| fs::metadata(dir.join(path)).unwrap().modified().unwrap();
        let previous_base = modified(base);
        let previous_mid = modified(mid);
        prepare_shared_target(&mirror, &ctx, false);
        assert_eq!(modified(base), previous_base);
        assert_eq!(modified(mid), previous_mid);
        prepare_shared_target(&mirror, &ctx, true);
        assert_eq!(modified(base), previous_base);
        assert!(modified(mid) > previous_mid);
        fs::write(dir.join(LAST_MIRROR_MARKER), "another mirror").unwrap();
        prepare_shared_target(&mirror, &ctx, false);
        assert!(modified(base) > previous_base);
        let _ = fs::remove_dir_all(&dir);
    }

    /// Real toolchain: a leaf edit checks only `-p leaf`; a mid signature change checks `mid` and
    /// its reverse-dependent `leaf`, whose stale call is rejected; a manifest container in the
    /// check set falls back to `--workspace`.
    #[test]
    fn workspace_checks_are_scoped_to_the_affected_packages() {
        if std::env::var("SACE_RS_SCOPE").is_ok_and(|v| v.trim() == "0") {
            return;
        }
        let dir = workspace("cargo");
        let mut snap = import::import_repo(&dir).unwrap();
        let mut state = state_for(&dir);
        let leaf = sym(&snap, "crates/leaf/src/lib.rs", "leaf");
        let mid = sym(&snap, "crates/mid/src/lib.rs", "mid");

        let to_check = edit(
            &mut snap,
            &leaf,
            "pub fn leaf() -> u32 {\n    mid::mid() + 2\n}",
        );
        let v = validate_scoped(&mut state, &snap, &to_check, Engine::Cargo);
        assert!(v.diagnostics.is_empty(), "{:?}", v.diagnostics);
        assert_eq!(v.packages, Some(vec!["leaf".to_string()]));
        assert_eq!(v.to_json()["packages"], json!(["leaf"]));

        let to_check = edit(
            &mut snap,
            &mid,
            "pub fn mid(x: u32) -> u32 {\n    basis::base() + x\n}",
        );
        let v = validate_scoped(&mut state, &snap, &to_check, Engine::Cargo);
        assert_eq!(
            v.packages,
            Some(vec!["leaf".to_string(), "mid".to_string()])
        );
        assert!(
            v.diagnostics
                .iter()
                .any(|d| d.symbol_id == leaf && d.message.contains("E0061")),
            "the reverse-dependent's stale call is checked: {:?}",
            v.diagnostics
        );

        let to_check = edit(
            &mut snap,
            &mid,
            "pub fn mid() -> u32 {\n    basis::base() + 1\n}",
        );
        let v = validate_scoped(&mut state, &snap, &to_check, Engine::Cargo);
        assert!(v.diagnostics.is_empty(), "{:?}", v.diagnostics);

        // A `Cargo.toml` container in the check set (another adapter's file) keeps `--workspace`.
        let cid = snap.symbols[&leaf].container_id.clone();
        let mut manifest = snap.containers[&cid].clone();
        manifest.container_id = "ctr_leaf_manifest".into();
        manifest.path_meta = "crates/leaf/Cargo.toml".into();
        manifest.language = "toml".into();
        manifest.members = vec!["sym_leaf_manifest".into()];
        let mut entry = snap.symbols[&leaf].clone();
        entry.symbol_id = "sym_leaf_manifest".into();
        entry.container_id = manifest.container_id.clone();
        entry.language = "toml".into();
        snap.containers
            .insert(manifest.container_id.clone(), manifest);
        snap.symbols.insert(entry.symbol_id.clone(), entry);
        let v = validate_scoped_with_hints(
            &mut state,
            &snap,
            &set(&[leaf.as_str(), "sym_leaf_manifest"]),
            Engine::Cargo,
            ValidateHints {
                direct_packages_only: true,
                advisory: false,
            },
        );
        assert!(v.diagnostics.is_empty(), "{:?}", v.diagnostics);
        assert_eq!(v.packages, None, "{:?}", v.to_json());
        let _ = fs::remove_dir_all(&dir);
    }
}

#[cfg(test)]
mod nested_path_dep_tests {
    //! #92: a nested Cargo workspace whose members reach `path` packages elsewhere in the repo
    //! (`../../../../crates/dep`), transitively and through workspace inheritance.
    use super::*;

    const APP_LIB: &str = "pub fn app() -> u32 {\n    dep::dep()\n}\n";
    const DEP_LIB: &str = "pub fn dep() -> u32 {\n    leaf::leaf() + 1\n}\n";

    /// A repo whose root virtual workspace owns `crates/{dep,leaf}` (inheriting `version` /
    /// `edition`, `dep -> ../leaf`), plus a nested standalone workspace `workspaces/wq` whose
    /// member `crates/app` depends on `dep` two workspace levels up. `extra` adds files.
    fn repo(name: &str, extra: &[(&str, &str)]) -> (PathBuf, Snapshot, CheckState) {
        let dir =
            std::env::temp_dir().join(format!("sace-rs-nested-{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let base = [
            (
                "Cargo.toml",
                "[workspace]\nmembers = [\"crates/*\"]\nresolver = \"2\"\n\n[workspace.package]\nversion = \"0.1.0\"\nedition = \"2021\"\n",
            ),
            (
                "crates/leaf/Cargo.toml",
                "[package]\nname = \"leaf\"\nversion.workspace = true\nedition.workspace = true\n",
            ),
            (
                "crates/leaf/src/lib.rs",
                "pub fn leaf() -> u32 {\n    1\n}\n",
            ),
            (
                "crates/dep/Cargo.toml",
                "[package]\nname = \"dep\"\nversion.workspace = true\nedition.workspace = true\n\n[dependencies]\nleaf = { path = \"../leaf\" }\n",
            ),
            ("crates/dep/src/lib.rs", DEP_LIB),
            (
                "workspaces/wq/Cargo.toml",
                "[workspace]\nmembers = [\"crates/*\"]\nresolver = \"2\"\n",
            ),
            (
                "workspaces/wq/crates/app/Cargo.toml",
                "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\ndep = { path = \"../../../../crates/dep\" }\n",
            ),
            ("workspaces/wq/crates/app/src/lib.rs", APP_LIB),
        ];
        for (rel, text) in base.iter().chain(extra) {
            let p = dir.join(rel);
            fs::create_dir_all(p.parent().unwrap()).unwrap();
            fs::write(p, text).unwrap();
        }
        let dir = fs::canonicalize(&dir).unwrap();
        let snap = import::import_repo(&dir).unwrap();
        let mut state = CheckState::default();
        state.note_root(&dir);
        (dir, snap, state)
    }

    fn sym(snap: &Snapshot, path: &str, name: &str) -> String {
        snap.symbols
            .values()
            .find(|s| s.display_name == name && snap.containers[&s.container_id].path_meta == path)
            .unwrap_or_else(|| panic!("no {name} in {path}"))
            .symbol_id
            .clone()
    }

    fn set(ids: &[&str]) -> BTreeSet<String> {
        ids.iter().map(|s| (*s).to_string()).collect()
    }

    /// Stage a new body the way `write_symbol` does (contract re-derived).
    fn edit(snap: &mut Snapshot, sid: &str, body: &str) {
        let sv = snap.symbols.get_mut(sid).unwrap();
        sv.body = body.to_string();
        sv.contract = crate::model::Contract::new("rust", surface_for(body));
        sv.rehash();
    }

    /// Replay is keyed on the files of every external path package (built as a prebuilt
    /// dependency of the replayed units): an edit or whole-file delete of one forces a
    /// re-capture; a file outside the mirror that is not external does not.
    #[test]
    fn scoped_fingerprint_tracks_external_path_package_edits() {
        let absent = std::env::temp_dir().join("sace_rs_ext_fp_absent");
        let mirror = Mirror {
            scratch: absent.join("workspaces/wq"),
            paths: PathMap::new(Path::new("/repo"), Path::new("/repo/workspaces/wq")),
            workspace_mode: true,
            scope: None,
            layout: Some(absent),
            external: set(&["crates/dep"]),
        };
        let projections = |dep: &str, other: &str| -> BTreeMap<String, Projection> {
            [
                ("crates/dep/src/lib.rs", dep),
                ("crates/other/src/lib.rs", other),
            ]
            .into_iter()
            .map(|(path, text)| {
                (
                    path.to_string(),
                    Projection {
                        path: path.to_string(),
                        text: text.to_string(),
                        map: Vec::new(),
                    },
                )
            })
            .collect()
        };
        let ctr = BTreeMap::new();
        let fp = |p: &BTreeMap<String, Projection>, deleted: &BTreeSet<String>| {
            let ctx = Ctx {
                root: PathBuf::new(),
                manifest_dir: PathBuf::new(),
                scratch_parent: PathBuf::new(),
                target_dir: PathBuf::new(),
                projections: p,
                ctr_of_path: &ctr,
                deleted,
                all_targets: false,
                touched: None,
                hints: ValidateHints::default(),
            };
            scoped_fingerprint(&mirror, &ctx, &[], &BTreeSet::new())
        };
        let none = BTreeSet::new();
        let base = fp(&projections("dep v1", "other v1"), &none);
        assert_ne!(
            base,
            fp(&projections("dep v2", "other v1"), &none),
            "an external package edit forces a re-capture"
        );
        assert_ne!(
            base,
            fp(
                &projections("dep v1", "other v1"),
                &set(&["crates/dep/src/gone.rs"])
            ),
            "an external package file delete forces a re-capture"
        );
        assert_eq!(
            base,
            fp(&projections("dep v1", "other v2"), &none),
            "a non-external file outside the mirror is not an input"
        );
    }

    #[test]
    fn external_path_packages_are_the_transitive_closure_outside_the_nested_workspace() {
        let (dir, _snap, mut state) = repo("closure", &[]);
        let nested = dir.join("workspaces/wq");
        let meta = metadata(&mut state.meta, &nested).unwrap();
        let ext = external_path_packages(&mut state, &dir, &nested, &meta).unwrap();
        assert_eq!(ext, set(&["crates/dep", "crates/leaf"]));
        let _ = fs::remove_dir_all(&dir);
    }

    // `Engine::Cargo` only: `auto` / `rustc` capture through the adapter binary as
    // `RUSTC_WRAPPER`, which a unit-test harness is not. Direct-rustc replay of the #92 shape is
    // covered through the real binary in `tests/nested_workspace_parent_deps.rs`.

    /// Real toolchain: the #92 shape (inherited `version` / `edition`, a transitive `../leaf`)
    /// type-checks, routed to the nested workspace.
    #[test]
    fn nested_workspace_with_parent_repo_path_deps_validates() {
        let (dir, snap, mut state) = repo("ok", &[]);
        let app = sym(&snap, "workspaces/wq/crates/app/src/lib.rs", "app");
        let v = validate_scoped(&mut state, &snap, &set(&[&app]), Engine::Cargo);
        assert!(v.diagnostics.is_empty(), "{:?}", v.to_json());
        assert_eq!(
            v.manifest_dirs,
            vec![dir.join("workspaces/wq").to_string_lossy().into_owned()]
        );
        let _ = fs::remove_dir_all(&dir);
    }

    /// Real toolchain: the snapshot's edit of a parent-repo crate is overlaid in the scratch
    /// mirror (never on disk), so a nested caller left stale is rejected; the unchanged snapshot
    /// then checks clean again (overlay restored).
    #[test]
    fn edited_parent_crate_is_overlaid_and_rejects_a_stale_nested_caller() {
        let (dir, snap, mut state) = repo("edit", &[]);
        let app = sym(&snap, "workspaces/wq/crates/app/src/lib.rs", "app");
        let dep = sym(&snap, "crates/dep/src/lib.rs", "dep");
        let v = validate_scoped(&mut state, &snap, &set(&[&app]), Engine::Cargo);
        assert!(v.diagnostics.is_empty(), "{:?}", v.to_json());
        let mut edited = snap.clone();
        edit(
            &mut edited,
            &dep,
            "pub fn dep(x: u32) -> u32 {\n    leaf::leaf() + x\n}",
        );
        let v = validate_scoped(&mut state, &edited, &set(&[&dep, &app]), Engine::Cargo);
        assert!(
            v.diagnostics
                .iter()
                .any(|d| d.symbol_id == app && d.message.contains("E0061")),
            "stale nested caller rejected: {:?}",
            v.diagnostics
        );
        assert_eq!(
            fs::read_to_string(dir.join("crates/dep/src/lib.rs")).unwrap(),
            DEP_LIB,
            "repo root is never written"
        );
        let v = validate_scoped(&mut state, &snap, &set(&[&app]), Engine::Cargo);
        assert!(v.diagnostics.is_empty(), "{:?}", v.to_json());
        let _ = fs::remove_dir_all(&dir);
    }

    /// A relative path dependency that climbs above the import root fails closed with an
    /// explicit diagnostic instead of an `ENOENT` from cargo.
    #[test]
    fn path_dependency_escaping_the_repo_root_is_rejected() {
        let outside_name = format!("sace-rs-nested-outside-{}", std::process::id());
        let outside = std::env::temp_dir().join(&outside_name);
        let _ = fs::remove_dir_all(&outside);
        fs::create_dir_all(outside.join("src")).unwrap();
        fs::write(
            outside.join("Cargo.toml"),
            "[package]\nname = \"far\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[workspace]\n",
        )
        .unwrap();
        fs::write(outside.join("src/lib.rs"), "pub fn far() {}\n").unwrap();
        let manifest = format!(
            "[package]\nname = \"esc\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\nfar = {{ path = \"../../../../../{outside_name}\" }}\n"
        );
        let (dir, snap, mut state) = repo(
            "escape",
            &[
                ("workspaces/wq/crates/esc/Cargo.toml", manifest.as_str()),
                ("workspaces/wq/crates/esc/src/lib.rs", "pub fn esc() {}\n"),
            ],
        );
        let esc = sym(&snap, "workspaces/wq/crates/esc/src/lib.rs", "esc");
        let v = validate_scoped(&mut state, &snap, &set(&[&esc]), Engine::Cargo);
        assert!(
            v.diagnostics
                .iter()
                .any(|d| d.message.contains("resolves outside the repo root")),
            "{:?}",
            v.diagnostics
        );
        let _ = fs::remove_dir_all(&dir);
        let _ = fs::remove_dir_all(&outside);
    }
    #[test]
    fn nested_workspace_can_use_the_repo_root_package() {
        let (dir, snap, mut state) = repo(
            "root-package",
            &[
                (
                    "Cargo.toml",
                    "[package]\nname = \"anchor\"\nversion.workspace = true\nedition.workspace = true\n\n[workspace]\nmembers = [\"crates/*\"]\nresolver = \"2\"\n\n[workspace.package]\nversion = \"0.1.0\"\nedition = \"2021\"\n",
                ),
                ("src/lib.rs", "pub fn value() -> u32 { 42 }\n"),
                (
                    "workspaces/wq/crates/app/Cargo.toml",
                    "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\nanchor = { path = \"../../../..\" }\n",
                ),
                (
                    "workspaces/wq/crates/app/src/lib.rs",
                    "pub fn app() -> u32 { anchor::value() }\n",
                ),
            ],
        );
        let app = sym(&snap, "workspaces/wq/crates/app/src/lib.rs", "app");
        let result = validate_scoped(&mut state, &snap, &set(&[&app]), Engine::Cargo);
        assert!(result.diagnostics.is_empty(), "{:?}", result.to_json());
        assert!(!dir.join("Cargo.lock").exists());
        let _ = fs::remove_dir_all(&dir);
    }
}

#[cfg(test)]
#[test]
fn windows_diagnostic_paths_resolve_on_every_host() {
    let paths = PathMap {
        root_prefix: String::new(),
        sub_prefix: "tools/check".into(),
    };
    assert_eq!(paths.to_snapshot(r"src\lib.rs"), "tools/check/src/lib.rs");
    assert_eq!(paths.to_snapshot(r"C:\repo\lib.rs"), "C:/repo/lib.rs");
    assert_eq!(
        paths.to_snapshot(r"\\server\share\lib.rs"),
        "//server/share/lib.rs"
    );
    assert_eq!(
        paths.to_mirror(r"tools\check\src\removed.rs").as_deref(),
        Some("src/removed.rs"),
    );
    let mirror = Mirror {
        scratch: PathBuf::from(r"C:\mirror\tools\check"),
        paths,
        workspace_mode: true,
        scope: None,
        layout: Some(PathBuf::from(r"\\?\C:\mirror")),
        external: BTreeSet::new(),
    };
    let projection = Projection {
        path: "tools/check/src/lib.rs".into(),
        text: "fn f() {}\n".into(),
        map: Vec::new(),
    };
    let rel = projection.path.clone();
    let projections = BTreeMap::from([(rel.clone(), projection)]);
    let containers = BTreeMap::from([(rel, "ctr_lib".into())]);
    let message = json!({
        "level": "error",
        "message": "file not found for module",
        "code": {"code": "E0583"},
        "spans": [{"file_name": r"C:\mirror\tools\check\src\lib.rs", "line_start": 1}]
    });
    let diagnostic = rustc_to_diag(&message, &mirror, &projections, &containers).unwrap();
    assert_eq!(diagnostic.symbol_id, "ctr_lib");
}

/// Normalize compiler paths for comparison, including canonical Windows paths.
pub(crate) fn compiler_path(path: &str) -> String {
    let path = path.replace('\\', "/");
    if let Some(unc) = path.strip_prefix("//?/UNC/") {
        return format!("//{unc}");
    }
    path.strip_prefix("//?/").map_or(path.clone(), String::from)
}

fn compiler_path_is_absolute(path: &str) -> bool {
    path.starts_with('/')
        || matches!(path.as_bytes(), [drive, b':', b'/', ..] if drive.is_ascii_alphabetic())
}

fn compiler_relative_to<'a>(path: &'a str, base: &Path) -> Option<&'a str> {
    let base = compiler_path(&base.to_string_lossy());
    path.strip_prefix(base.trim_end_matches('/'))?
        .strip_prefix('/')
}

/// Seed the scratch tree with copies and restore files from the previous overlay on reuse.
fn sync_base_tree(
    state: &mut CheckState,
    source: &Path,
    manifest_dir: &Path,
    mirror: &Path,
    overlay: &BTreeMap<String, Vec<u8>>,
    deleted: &BTreeSet<String>,
) -> Result<(), String> {
    if let Some(manifests) = state.mirrored_manifests.get(mirror) {
        let previous = state.last_overlay.get(mirror).into_iter().flatten();
        for relative in previous.chain(manifests) {
            if overlay.contains_key(relative) || deleted.contains(relative) {
                continue;
            }
            let from = source.join(relative);
            let to = mirror.join(relative);
            if from.is_file() {
                mirror_file(&from, &to)?;
            } else {
                let _ = fs::remove_file(to);
            }
        }
    } else {
        let mut base: BTreeSet<String> = mirror_base_files(source).into_iter().collect();
        if let Ok(workspace) = manifest_dir.strip_prefix(source)
            && !workspace.as_os_str().is_empty()
        {
            // Preserve nested toolchain pins, lockfiles and Cargo configs even if untracked.
            let prefix = compiler_path(&workspace.to_string_lossy());
            base.extend(
                mirror_base_files(manifest_dir)
                    .into_iter()
                    .map(|file| join_prefix(&prefix, &file)),
            );
        }
        for relative in &base {
            if !overlay.contains_key(relative) && !deleted.contains(relative) {
                mirror_file(&source.join(relative), &mirror.join(relative))?;
            }
        }
        let mut existing = Vec::new();
        walk_tree(mirror, &mut existing);
        for relative in existing {
            if !base.contains(&relative) && !overlay.contains_key(&relative) {
                let _ = fs::remove_file(mirror.join(relative));
            }
        }
        let manifests = base
            .into_iter()
            .filter(|relative| {
                Path::new(relative)
                    .file_name()
                    .is_some_and(|f| f == "Cargo.toml")
            })
            .collect();
        state
            .mirrored_manifests
            .insert(mirror.to_path_buf(), manifests);
    }
    Ok(())
}

/// Cargo's no-deps metadata identifies workspace members but does not list local patch sources.
/// Treat other in-repo packages as potential prebuilt inputs when caching direct-rustc results.
fn possible_dependency_packages<'a>(
    root: &Path,
    source: &Path,
    manifest_dir: &Path,
    meta: &Value,
    files: impl IntoIterator<Item = &'a str>,
) -> BTreeSet<String> {
    let workspace_manifest = manifest_dir.join("Cargo.toml");
    let members: BTreeSet<PathBuf> = meta["packages"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|package| package["manifest_path"].as_str())
        .map(PathBuf::from)
        .map(|manifest| fs::canonicalize(&manifest).unwrap_or(manifest))
        .collect();
    files
        .into_iter()
        .filter(|file| {
            Path::new(file)
                .file_name()
                .is_some_and(|name| name == "Cargo.toml")
        })
        .filter_map(|file| {
            let manifest = source.join(file);
            if manifest == workspace_manifest || members.contains(&manifest) {
                return None;
            }
            let directory = manifest.parent()?.strip_prefix(root).ok()?;
            Some(compiler_path(&directory.to_string_lossy()))
        })
        .collect()
}

struct SnapshotMirror {
    root: PathBuf,
    _lock: fs::File,
}

struct SnapshotMirrorFiles {
    source_root: PathBuf,
    build_inputs_key: String,
    overlays: BTreeMap<String, Option<String>>,
}

fn is_cargo_manifest(path: &str) -> bool {
    path.rsplit('/').next() == Some("Cargo.toml")
}

fn remove_mirror_file(path: &Path) -> Result<(), String> {
    match fs::remove_file(path) {
        Ok(()) => Ok(()),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(format!("remove {}: {e}", path.display())),
    }
}

fn sync_snapshot_base(
    source: &Path,
    mirror: &Path,
    overlay: &BTreeMap<String, Option<String>>,
) -> Result<(), String> {
    let base: BTreeSet<String> = mirror_base_files(source)
        .into_iter()
        .filter(|p| !is_cargo_manifest(p))
        .collect();
    for path in &base {
        if !overlay.contains_key(path) {
            mirror_file(&source.join(path), &mirror.join(path))?;
        }
    }
    let mut existing = Vec::new();
    walk_tree(mirror, &mut existing);
    for path in existing {
        if !base.contains(&path) && !overlay.contains_key(&path) {
            remove_mirror_file(&mirror.join(path))?;
        }
    }
    Ok(())
}

/// A repository-layout mirror whose Cargo manifests all come from the graph. A worker
/// keeps its files and Cargo target warm between checks, even when validating another ref.
fn sync_snapshot_mirror(
    state: &mut CheckState,
    source_root: &Path,
    projections: &BTreeMap<String, Projection>,
    deleted: &BTreeSet<String>,
) -> Result<SnapshotMirror, String> {
    let key = manifest_cache_key(source_root);
    let explicit = state.explicit_scratch();
    let cache = state.scratch_root();
    let parent = if explicit {
        cache.join(format!("{key}-snapshot"))
    } else {
        cache.join(format!("{key}-snapshot-p{}", std::process::id()))
    };
    fs::create_dir_all(&parent).map_err(|e| format!("mkdir {}: {e}", parent.display()))?;
    let parent = fs::canonicalize(&parent).map_err(|e| format!("canonicalize mirror: {e}"))?;
    if !explicit {
        state.owned_scratches.insert(parent.clone());
    }
    let lock = fs::OpenOptions::new()
        .create(true)
        .truncate(false)
        .write(true)
        .open(parent.join(".sace.lock"))
        .map_err(|e| format!("open snapshot mirror lock: {e}"))?;
    lock.lock()
        .map_err(|e| format!("lock snapshot mirror: {e}"))?;
    let root = parent.join("repo");
    fs::create_dir_all(&root).map_err(|e| format!("mkdir {}: {e}", root.display()))?;
    // Forget the previous state until sync succeeds. A partial sync retries from the base.
    let previous = state.snapshot_mirrors.remove(&root);
    state.meta.mirror_keys.remove(&root);
    let mut next = BTreeMap::new();
    for (path, file) in projections {
        if path
            .split('/')
            .any(|p| matches!(p, "" | "." | "..") || p.contains(':'))
        {
            return Err(format!("unsafe path in Cargo snapshot: {path}"));
        }
        next.insert(path.clone(), Some(sha256_hex(file.text.as_bytes())));
    }
    for path in deleted {
        next.entry(path.clone()).or_insert(None);
    }
    if let Some(previous) = &previous {
        for path in previous.overlays.keys().filter(|p| !next.contains_key(*p)) {
            let source = source_root.join(path);
            if !is_cargo_manifest(path) && source.is_file() {
                mirror_file(&source, &root.join(path))?;
            } else {
                remove_mirror_file(&root.join(path))?;
            }
        }
    } else {
        sync_snapshot_base(source_root, &root, &next)?;
    }
    for (path, hash) in &next {
        if previous.as_ref().and_then(|p| p.overlays.get(path)) == Some(hash)
            && path.rsplit('/').next() != Some("Cargo.lock")
        {
            continue;
        }
        let dest = root.join(path);
        if let Some(file) = projections.get(path) {
            write_if_changed(&dest, file.text.as_bytes())?;
        } else {
            remove_mirror_file(&dest)?;
        }
    }
    let mut build_inputs = String::new();
    for (path, hash) in next
        .iter()
        .filter(|(path, _)| PackageScope::is_build_config(path))
    {
        _ = writeln!(
            build_inputs,
            "{path}|{}",
            hash.as_deref().unwrap_or("deleted")
        );
    }
    let build_inputs_key = sha256_hex(build_inputs.as_bytes());
    state
        .meta
        .mirror_keys
        .insert(root.clone(), build_inputs_key.clone());
    state.snapshot_mirrors.insert(
        root.clone(),
        SnapshotMirrorFiles {
            source_root: source_root.to_path_buf(),
            build_inputs_key,
            overlays: next,
        },
    );
    Ok(SnapshotMirror { root, _lock: lock })
}
