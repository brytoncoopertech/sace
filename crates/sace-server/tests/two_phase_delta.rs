//! Issue #12: the delta-native split two-phase commit (`reanalyze_tx_delta` +
//! `phase1_check_delta` + `phase2_cas_delta`) driven by `RepoCommitter` on a real `SqliteStore`.
//!
//! - Parity: the split path lands byte-identical commits / snapshots to the engine's own
//!   single-lock `commit_delta_fast`, and enforces every Phase 2 guard (write conflict, scope
//!   collision, signature skew vs a concurrent caller add, the multi-dependency
//!   `deps(impacted)` CAS set of `proofs/SACE/NetworkTxServer.lean`, container conflict).
//! - Scale: on a 5,000-symbol repo parallel two-phase commits write `O(k)` bytes of WAL each
//!   (never a full snapshot) and Phase 2 lands in well under 10 ms.

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use sace_engine::commit::{
    CheckedDeltaTx, Phase2DeltaOutcome, Phase2Outcome, phase1_check_delta, phase2_cas,
    phase2_cas_delta, reanalyze_tx, reanalyze_tx_delta,
};
use sace_engine::{
    CommitEngine, CommitError, CommitMeta, CompatClass, LanguageAdapter, ObjectStore,
    SoundnessMode, TxHandle,
};
use sace_model::{
    Commit, Container, ContainerId, Contract, DependencyEdge, Diagnostic, EdgeKind,
    ProjectedContainer, Snapshot, SymbolId, SymbolVersion,
};
use sace_server::compiler_pool::{
    CommitOutcome, CompilerPool, CompilerPoolConfig, Phase2Path, RepoCommitter, SharedStore,
};
use sace_store_sqlite::SqliteStore;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};
use std::time::Duration;

/// Test adapter. Body lines are rules checked against the overlay's live contract surfaces:
/// - `expects <callee> <surface>`: `callee`'s surface must equal `surface`;
/// - `unless-both <a> <sa> <b> <sb>`: fails only when `a != sa` AND `b != sb` (Lean `cw3`).
#[derive(Debug, Default)]
struct RuleAdapter;

fn surface<'a>(overlay: &'a Snapshot, id: &str) -> Option<&'a str> {
    overlay
        .symbols
        .get(id)
        .filter(|sv| sv.alive)
        .map(|sv| sv.contract.surface.as_str())
}

impl LanguageAdapter for RuleAdapter {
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
        let mut diags = Vec::new();
        for sid in to_check {
            let Some(sv) = overlay.symbols.get(sid).filter(|sv| sv.alive) else {
                continue;
            };
            for line in sv.body.lines() {
                let words: Vec<&str> = line.split(' ').collect();
                let broken = match words.as_slice() {
                    ["expects", callee, want] => surface(overlay, callee) != Some(*want),
                    ["unless-both", a, want_a, b, want_b] => {
                        surface(overlay, a) != Some(*want_a) && surface(overlay, b) != Some(*want_b)
                    }
                    _ => false,
                };
                if broken {
                    diags.push(Diagnostic {
                        symbol_id: sid.clone(),
                        line: 1,
                        message: format!("`{sid}` rule `{line}` broken"),
                        suggestion: None,
                    });
                }
            }
        }
        if diags.is_empty() { Ok(()) } else { Err(diags) }
    }
    fn project_container(
        &self,
        _snapshot: &Snapshot,
        _container_id: &ContainerId,
    ) -> Result<ProjectedContainer, String> {
        Err("projection unsupported by the test adapter".into())
    }
}

fn named(id: &str, name: &str, ctr: &str, body: &str, face: &str, deps: &[&str]) -> SymbolVersion {
    let mut sv = SymbolVersion {
        symbol_id: id.into(),
        alive: true,
        language: "test".into(),
        kind: "function".into(),
        display_name: name.into(),
        namespace: "value".into(),
        container_id: ctr.into(),
        parent_id: None,
        visibility: "pub".into(),
        body: body.into(),
        doc: String::new(),
        contract: Contract::new("test", face),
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
        sym_ver: 0,
        source_line: None,
    };
    sv.rehash();
    sv
}

fn sym(id: &str, ctr: &str, body: &str, face: &str, deps: &[&str]) -> SymbolVersion {
    named(id, id, ctr, body, face, deps)
}

fn root_snapshot(ctrs: &[&str], syms: Vec<SymbolVersion>) -> Snapshot {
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
    Snapshot::from_maps(symbols, containers)
}

/// In-memory `SqliteStore` (delta commits, indexed point queries) on `main`.
fn sqlite_repo(ctrs: &[&str], syms: Vec<SymbolVersion>) -> Arc<Mutex<SqliteStore>> {
    let mut store = SqliteStore::open_in_memory(8).unwrap();
    store
        .ensure_root(root_snapshot(ctrs, syms), "main")
        .unwrap();
    assert!(store.supports_delta_commit());
    Arc::new(Mutex::new(store))
}

/// An open tx on `main`'s current HEAD.
fn tx_on_head(store: &Mutex<SqliteStore>, tx_id: u64, writes: Vec<SymbolVersion>) -> TxHandle {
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

fn committer(store: &Arc<Mutex<SqliteStore>>, max_workers: usize) -> RepoCommitter {
    let adapter: Arc<dyn LanguageAdapter> = Arc::new(RuleAdapter);
    let config = CompilerPoolConfig {
        max_workers,
        max_queue_depth: 64,
        retry_after_secs: 1,
    };
    let shared: SharedStore = store.clone();
    RepoCommitter::new(
        shared,
        CompilerPool::with_shared_adapter(config, &adapter),
        Arc::clone(&adapter),
    )
}

/// `(head commit, symbol_id -> version_hash, container_id -> container_hash)`.
type HeadState = (
    Commit,
    BTreeMap<SymbolId, String>,
    BTreeMap<ContainerId, String>,
);

/// [`HeadState`] at `main`.
fn head_state(store: &Mutex<SqliteStore>) -> HeadState {
    let (commit, snap) = store.lock().unwrap().head_snapshot("main").unwrap();
    let syms = snap
        .symbols
        .iter()
        .map(|(id, sv)| (id.clone(), sv.version_hash.clone()))
        .collect();
    let ctrs = snap
        .containers
        .iter()
        .map(|(id, c)| (id.clone(), c.container_hash.clone()))
        .collect();
    (commit, syms, ctrs)
}

fn landed(outcome: CommitOutcome) -> (Commit, Phase2Path) {
    match outcome {
        CommitOutcome::Committed { commit, path, .. } => (commit, path),
        other => panic!("commit must land, got {other:?}"),
    }
}

fn assert_rejected_on(outcome: &CommitOutcome, symbol: &str) {
    match outcome {
        CommitOutcome::Rejected(CommitError::ValidationFailed(diags)) => {
            assert!(diags.iter().any(|d| d.symbol_id == symbol), "{diags:?}");
        }
        other => panic!("must be rejected on `{symbol}`, got {other:?}"),
    }
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn split_delta_commit_is_byte_identical_to_commit_delta_fast() {
    let meta = CommitMeta {
        message: Some("issue-12 parity".into()),
        timestamp_ms: Some(1_700_000_000_000),
    };
    let ctrs = ["lib", "app", "util"];
    let seed = || {
        vec![
            sym("f", "lib", "v1", "fn(i32)", &[]),
            sym("g", "app", "expects f fn(i32)", "fn()", &["f"]),
            sym("k", "util", "v1", "fn()", &[]),
        ]
    };
    let engine_store = sqlite_repo(&ctrs, seed());
    let split_store = sqlite_repo(&ctrs, seed());
    let adapter = RuleAdapter;

    // Both txs share the root as base: the first lands fast-forward, the second onto a moved
    // HEAD (every staleness guard runs and passes).
    let mut engine = CommitEngine::new(4);
    let (first_id, second_id) = {
        let mut s = engine_store.lock().unwrap();
        let first = engine.begin_tx(&mut *s, "agent-a", "main").unwrap();
        let second = engine.begin_tx(&mut *s, "agent-b", "main").unwrap();
        engine
            .stage_write(
                &*s,
                &adapter,
                first,
                sym("k", "util", "v2", "fn(u8)", &[]),
                BTreeSet::new(),
            )
            .unwrap();
        engine
            .stage_write(
                &*s,
                &adapter,
                second,
                sym("f", "lib", "v2", "fn(i32)", &[]),
                BTreeSet::new(),
            )
            .unwrap();
        (first, second)
    };
    let first_tx = engine.active_tx(first_id).unwrap().clone();
    let second_tx = engine.active_tx(second_id).unwrap().clone();
    assert_eq!(
        split_store.lock().unwrap().get_ref("main").unwrap(),
        first_tx.base_commit,
        "identically seeded stores share the root commit"
    );

    let split = committer(&split_store, 2);
    for (tx_id, tx, want_path) in [
        (first_id, &first_tx, Phase2Path::FastForward),
        (second_id, &second_tx, Phase2Path::Orthogonal),
    ] {
        let via_engine = {
            let mut s = engine_store.lock().unwrap();
            engine
                .commit_with_meta(&mut *s, &adapter, tx_id, &meta)
                .unwrap()
        };
        let (via_split, path) = landed(split.two_phase_commit(tx, &meta).await.unwrap());
        assert_eq!(path, want_path);
        assert_eq!(
            via_split, via_engine,
            "identical commit (id, snapshot, seq, meta)"
        );
        assert_eq!(
            head_state(&split_store),
            head_state(&engine_store),
            "identical HEAD symbols / containers"
        );
    }
    let (head, syms, _) = head_state(&split_store);
    assert_eq!(head.seq, 2);
    assert_eq!(syms.len(), 3);
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn phase2_cas_delta_write_conflict_and_scope_collision() {
    let meta = CommitMeta::default();

    // Same symbol edited by two txs on one base: NeedsRebase naming it.
    let store = sqlite_repo(&["lib"], vec![sym("f", "lib", "v1", "fn()", &[])]);
    let c = committer(&store, 2);
    let a = tx_on_head(&store, 1, vec![sym("f", "lib", "v2 a", "fn()", &[])]);
    let b = tx_on_head(&store, 2, vec![sym("f", "lib", "v2 b", "fn()", &[])]);
    landed(c.two_phase_commit(&a, &meta).await.unwrap());
    match c.two_phase_commit(&b, &meta).await.unwrap() {
        CommitOutcome::NeedsRebase {
            conflicting_symbols,
            ..
        } => assert_eq!(conflicting_symbols, vec!["f".to_string()]),
        other => panic!("expected NeedsRebase, got {other:?}"),
    }

    // Two concurrent creates of the same `(container, namespace, name)` under different ids:
    // both pass Phase 1 on the base; Phase 2's indexed scope check rejects the second.
    let store = sqlite_repo(&["lib"], vec![sym("f", "lib", "v1", "fn()", &[])]);
    let c = committer(&store, 2);
    let a = tx_on_head(&store, 1, vec![named("x", "dup", "lib", "v1", "fn()", &[])]);
    let b = tx_on_head(&store, 2, vec![named("y", "dup", "lib", "v1", "fn()", &[])]);
    landed(c.two_phase_commit(&a, &meta).await.unwrap());
    match c.two_phase_commit(&b, &meta).await.unwrap() {
        CommitOutcome::Rejected(CommitError::ScopeCollision { existing, .. }) => {
            assert_eq!(existing, "x");
        }
        other => panic!("expected ScopeCollision, got {other:?}"),
    }
    let (_, syms, _) = head_state(&store);
    assert!(!syms.contains_key("y"));
}

/// `f: fn(i32)` in `lib`; one tx changes it to `fn(i64)`, the other adds caller `g` (in `app`)
/// expecting `fn(i32)`. Both pass Phase 1 on the shared base.
fn sig_vs_caller() -> (Arc<Mutex<SqliteStore>>, TxHandle, TxHandle) {
    let store = sqlite_repo(&["lib", "app"], vec![sym("f", "lib", "v1", "fn(i32)", &[])]);
    let sig_change = tx_on_head(&store, 1, vec![sym("f", "lib", "v2", "fn(i64)", &[])]);
    let caller_add = tx_on_head(
        &store,
        2,
        vec![sym("g", "app", "expects f fn(i32)", "fn()", &["f"])],
    );
    (store, sig_change, caller_add)
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn phase2_cas_delta_catches_signature_skew_vs_concurrent_caller_add_both_orders() {
    let meta = CommitMeta::default();
    for sig_first in [true, false] {
        // Stale detection itself (no auto-rebase): `Phase2DeltaOutcome::Stale` -> NeedsRebase.
        let (store, sig_change, caller_add) = sig_vs_caller();
        let c = committer(&store, 2).with_max_auto_rebases(0);
        let (first, second) = if sig_first {
            (&sig_change, &caller_add)
        } else {
            (&caller_add, &sig_change)
        };
        landed(c.two_phase_commit(first, &meta).await.unwrap());
        assert!(
            matches!(
                c.two_phase_commit(second, &meta).await.unwrap(),
                CommitOutcome::NeedsRebase { .. }
            ),
            "sig_first={sig_first}"
        );

        // With auto-rebase the O(k) re-validation on HEAD rejects it on `g`.
        let (store, sig_change, caller_add) = sig_vs_caller();
        let c = committer(&store, 2);
        let (first, second) = if sig_first {
            (&sig_change, &caller_add)
        } else {
            (&caller_add, &sig_change)
        };
        landed(c.two_phase_commit(first, &meta).await.unwrap());
        assert_rejected_on(&c.two_phase_commit(second, &meta).await.unwrap(), "g");
        assert_eq!(head_state(&store).0.seq, 1, "HEAD stays globally valid");
    }
}

/// `proofs/SACE/NetworkTxServer.lean` `counter_witness_cas_without_impacted_deps` (`cw3`): `h`
/// reads `f` and `k` and breaks only if BOTH changed. The tx changes `f`; a concurrent commit
/// changed `k`. Neither `tx.deps` nor `impacted = {h}` drifted, only `deps(impacted) ∋ k`.
fn multi_dep() -> (Arc<Mutex<SqliteStore>>, TxHandle, TxHandle) {
    let store = sqlite_repo(
        &["lib", "util", "app"],
        vec![
            sym("f", "lib", "v1", "fn(i32)", &[]),
            sym("k", "util", "v1", "fn()", &[]),
            sym(
                "h",
                "app",
                "unless-both f fn(i32) k fn()",
                "fn()",
                &["f", "k"],
            ),
        ],
    );
    let change_f = tx_on_head(&store, 1, vec![sym("f", "lib", "v2", "fn(i64)", &[])]);
    let change_k = tx_on_head(&store, 2, vec![sym("k", "util", "v2", "fn(u8)", &[])]);
    (store, change_f, change_k)
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn phase2_cas_delta_enforces_the_multi_dep_deps_of_impacted_cas_set() {
    let meta = CommitMeta::default();

    // Each change alone is valid.
    let (store, change_f, _) = multi_dep();
    landed(
        committer(&store, 2)
            .two_phase_commit(&change_f, &meta)
            .await
            .unwrap(),
    );

    // `k` lands first: `f`'s Phase 2 sees `h`'s other dependency drift -> Stale.
    let (store, change_f, change_k) = multi_dep();
    let c = committer(&store, 2).with_max_auto_rebases(0);
    landed(c.two_phase_commit(&change_k, &meta).await.unwrap());
    assert!(matches!(
        c.two_phase_commit(&change_f, &meta).await.unwrap(),
        CommitOutcome::NeedsRebase { .. }
    ));

    // With auto-rebase, Phase 1 re-runs on HEAD's O(k) slice and rejects `h`.
    let (store, change_f, change_k) = multi_dep();
    let c = committer(&store, 2);
    landed(c.two_phase_commit(&change_k, &meta).await.unwrap());
    assert_rejected_on(&c.two_phase_commit(&change_f, &meta).await.unwrap(), "h");
    let (head, _, _) = head_state(&store);
    assert_eq!(head.seq, 1);
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn phase2_cas_delta_rejects_concurrent_container_create() {
    let meta = CommitMeta::default();
    let store = sqlite_repo(&["lib"], vec![sym("f", "lib", "v1", "fn()", &[])]);
    let c = committer(&store, 2);
    let create = |tx_id| {
        let mut tx = tx_on_head(&store, tx_id, Vec::new());
        let mut ctr = Container::new("newmod", "test", "module", "newmod.test", false);
        ctr.rehash();
        tx.container_writes.insert("newmod".into(), ctr);
        tx.container_bases.insert("newmod".into(), None);
        tx
    };
    let (a, b) = (create(1), create(2));
    landed(c.two_phase_commit(&a, &meta).await.unwrap());
    match c.two_phase_commit(&b, &meta).await.unwrap() {
        CommitOutcome::NeedsRebase {
            conflicting_containers,
            ..
        } => assert_eq!(conflicting_containers, vec!["newmod".to_string()]),
        other => panic!("expected a container conflict, got {other:?}"),
    }
}

const SCALE_CONTAINERS: usize = 50;
const SCALE_PER: usize = 100;

/// Per-commit WAL ceiling of an `O(k)` delta commit. `SQLite` writes whole 4 KiB pages: one
/// single-symbol delta commit dirties ~40 b-tree pages (blob, delta, commit, ref, head-index and
/// FTS5 tables), ~160 KiB of WAL, independent of the repo size (asserted below). Issue #12's
/// 50 KB target is NOT met at page granularity; a full-snapshot write is ~26x larger.
const WAL_BUDGET_BYTES: u64 = 256 * 1024;

/// `50 x per`-symbol repo: `c<i>` holds `s<i>_<j>`; `s<i>_0` of every odd container calls
/// `s<i-1>_1` (depth-1 closures). Bodies are ~200 bytes (~1 MB of bodies at `per = 100`).
fn scale_repo(per: usize) -> Snapshot {
    let mut syms = Vec::new();
    let ctr_names: Vec<String> = (0..SCALE_CONTAINERS).map(|c| format!("c{c}")).collect();
    for (c, ctr) in ctr_names.iter().enumerate() {
        for j in 0..per {
            let id = format!("s{c}_{j}");
            let pad = "x".repeat(160);
            if j == 0 && c % 2 == 1 {
                let callee = format!("s{}_1", c - 1);
                let body = format!("expects {callee} fn()\n// {pad}");
                syms.push(sym(&id, ctr, &body, "fn()", &[&callee]));
            } else {
                syms.push(sym(&id, ctr, &format!("// {id} {pad}"), "fn()", &[]));
            }
        }
    }
    let refs: Vec<&str> = ctr_names.iter().map(String::as_str).collect();
    root_snapshot(&refs, syms)
}

fn scratch_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("sace-issue12-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn wal_len(db: &Path) -> u64 {
    std::fs::metadata(format!("{}-wal", db.display())).map_or(0, |m| m.len())
}

/// File-backed `50 x per`-symbol `SqliteStore`, reopened so its WAL holds no seeding frames: the
/// seeding store has no read-only pooled connections, so closing its writer (the last
/// connection) checkpoints and deletes the WAL.
fn seeded_scale_store(dir: &Path, per: usize) -> (PathBuf, Arc<Mutex<SqliteStore>>) {
    let db = dir.join("scale.sace.db");
    {
        let mut store = SqliteStore::open_with_pool(&db, 4, 0).unwrap();
        store.ensure_root(scale_repo(per), "main").unwrap();
    }
    let store = SqliteStore::open(&db, 4).unwrap();
    (db, Arc::new(Mutex::new(store)))
}

fn bench_timer() -> std::time::Instant {
    #[expect(
        clippy::disallowed_methods,
        reason = "benchmark wall-time of Phase 2 only; never feeds engine state"
    )]
    std::time::Instant::now()
}

/// An edit of `s<c>_2` (a leaf nobody calls, `fn()` face kept).
fn leaf_edit(c: usize, tag: &str) -> SymbolVersion {
    sym(
        &format!("s{c}_2"),
        &format!("c{c}"),
        &format!("// edited by {tag}"),
        "fn()",
        &[],
    )
}

/// Eight parallel orthogonal `two_phase_commit`s on a fresh-WAL `50 x per`-symbol repo, then one
/// legacy full-snapshot `phase2_cas` (`put_snapshot`) on the same store: `(WAL bytes per delta
/// commit, WAL bytes of the full-snapshot commit)`.
async fn wal_bytes(per: usize) -> (u64, u64) {
    let dir = scratch_dir(&format!("wal{per}"));
    let (db, store) = seeded_scale_store(&dir, per);
    assert_eq!(
        wal_len(&db),
        0,
        "fresh WAL: every byte below is written by the commits under test"
    );
    let committer = Arc::new(committer(&store, 4));
    let n: u64 = 8;
    let txs: Vec<TxHandle> = (0..n)
        .map(|i| {
            let c = usize::try_from(i).unwrap() * 6;
            tx_on_head(&store, i + 1, vec![leaf_edit(c, &format!("tx{i}"))])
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
                assert_eq!(phase1_runs, 1, "orthogonal commits never re-run Phase 1");
                paths.push(path);
            }
            other => panic!("orthogonal commit must land, got {other:?}"),
        }
    }
    assert_eq!(
        paths
            .iter()
            .filter(|p| **p == Phase2Path::FastForward)
            .count(),
        1
    );
    let per_commit = wal_len(&db) / n;

    let tx = tx_on_head(&store, 100, vec![leaf_edit(49, "full")]);
    let wal_before_full = wal_len(&db);
    {
        let mut s = store.lock().unwrap();
        let base = s.get_snapshot(&tx.base_snapshot_id).unwrap();
        let ready = reanalyze_tx(&RuleAdapter, &base, &tx).unwrap();
        let checked = CommitEngine::phase1_check_full(
            &RuleAdapter,
            &base,
            &ready.writes,
            &ready.order_touched,
            ready.container_ops(),
        )
        .unwrap();
        let out = phase2_cas(
            &mut *s,
            &RuleAdapter,
            &ready,
            &base,
            &checked,
            &CommitMeta::default(),
        );
        assert!(matches!(out, Ok(Phase2Outcome::Landed { .. })));
    }
    let full_bytes = wal_len(&db).saturating_sub(wal_before_full);
    let (head, syms, _) = head_state(&store);
    assert_eq!(head.seq, n + 1);
    assert_eq!(syms.len(), SCALE_CONTAINERS * per);
    drop(committer);
    drop(store);
    let _ = std::fs::remove_dir_all(&dir);
    (per_commit, full_bytes)
}

/// Serialize the two 5,000-symbol `SQLite` scale tests so the 4-thread parallel writer test does
/// not starve the `< 10 ms` latency benchmark on 2-vCPU CI runners.
static SCALE_TEST_LOCK: tokio::sync::Mutex<()> = tokio::sync::Mutex::const_new(());

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn five_thousand_symbol_sqlite_parallel_two_phase_commits_write_o_k_bytes() {
    let _guard = SCALE_TEST_LOCK.lock().await;
    let (small, small_full) = wal_bytes(10).await;
    let (large, large_full) = wal_bytes(SCALE_PER).await;
    println!(
        "ISSUE12 WAL bytes per parallel two_phase_commit: 500 symbols {small} B, 5,000 symbols \
         {large} B; one legacy full-snapshot phase2_cas: 500 symbols {small_full} B, 5,000 \
         symbols {large_full} B"
    );
    assert!(
        large < WAL_BUDGET_BYTES,
        "O(k) delta commit wrote {large} B of WAL (budget {WAL_BUDGET_BYTES})"
    );
    // O(k): 10x the symbols, (nearly) the same bytes per commit; a full snapshot grows with n.
    assert!(
        large <= small + small / 2,
        "delta commit bytes must not grow with the repo ({small} B -> {large} B)"
    );
    assert!(
        large_full > 10 * large,
        "the WAL yardstick must see the full snapshot write ({large_full} B vs {large} B)"
    );
}

#[test]
fn five_thousand_symbol_sqlite_phase2_cas_delta_lands_under_10ms() {
    let _guard = SCALE_TEST_LOCK.blocking_lock();
    let dir = scratch_dir("latency");
    let (_db, store) = seeded_scale_store(&dir, SCALE_PER);
    let meta = CommitMeta::default();
    let mut ff = Vec::new();
    let mut orthogonal = Vec::new();
    for round in 0..9 {
        // `lead` lands fast-forward; `measured` (same base) then lands onto the moved HEAD,
        // running every O(k) staleness guard.
        let lead = tx_on_head(&store, 1, vec![leaf_edit(round, "lead")]);
        let measured = tx_on_head(&store, 2, vec![leaf_edit(round + 20, "measured")]);
        let mut s = store.lock().unwrap();
        let prepare = |s: &SqliteStore, tx: &TxHandle| -> (TxHandle, CheckedDeltaTx) {
            let ready = reanalyze_tx_delta(s, &RuleAdapter, tx).unwrap();
            let checked =
                phase1_check_delta(s, &RuleAdapter, &ready, &ready.base_snapshot_id).unwrap();
            (ready, checked)
        };
        let (lead_ready, lead_checked) = prepare(&s, &lead);
        let (measured_ready, measured_checked) = prepare(&s, &measured);
        for (ready, checked, want_ff, samples) in [
            (&lead_ready, &lead_checked, true, &mut ff),
            (&measured_ready, &measured_checked, false, &mut orthogonal),
        ] {
            let t = bench_timer();
            let out = phase2_cas_delta(
                &mut *s,
                &RuleAdapter,
                ready,
                checked,
                &meta,
                sace_engine::CommitPins::NONE,
            )
            .unwrap();
            samples.push(t.elapsed());
            match out {
                Phase2DeltaOutcome::Landed { fast_forward, .. } => {
                    assert_eq!(fast_forward, want_ff);
                }
                Phase2DeltaOutcome::Stale { .. } => panic!("orthogonal edit must not be stale"),
            }
        }
    }
    ff.sort();
    orthogonal.sort();
    let (ff_median, orth_median) = (ff[ff.len() / 2], orthogonal[orthogonal.len() / 2]);
    println!(
        "ISSUE12 5k-symbol SQLite phase2_cas_delta median: fast-forward {} us, orthogonal \
         (all staleness guards) {} us; max {} us",
        ff_median.as_micros(),
        orth_median.as_micros(),
        orthogonal.last().map_or(0, Duration::as_micros)
    );
    assert!(ff_median < Duration::from_millis(10), "{ff:?}");
    assert!(orth_median < Duration::from_millis(10), "{orthogonal:?}");
    assert_eq!(
        store.lock().unwrap().head_snapshot("main").unwrap().0.seq,
        18
    );
    let _ = std::fs::remove_dir_all(&dir);
}
