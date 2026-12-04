//! Deterministic Simulation Tests (DST) + Property Tests (`proptest`) verifying
//! that `sace-engine` (including `SqliteStore` bounded-RAM cache) obeys EVERY Lean 4 & Quint theorem.

use proptest::prelude::*;
use sace_engine::{
    CommitEngine, CommitError, MemoryStore, MergeEngine, MergeOutcome, ObjectStore, SoundnessMode,
    WarningCursor,
};
use sace_model::{Container, Contract, Snapshot};
use sace_sim::{MockAdapter, MockBody, make_symbol, run_seeded_dst};
use sace_store_sqlite::SqliteStore;
use std::collections::{BTreeMap, BTreeSet};

#[test]
fn dst_100_seeds_static_sound_adapter() {
    for seed in 1..=100u64 {
        run_seeded_dst(seed, 80, SoundnessMode::StaticSound).unwrap_or_else(|e| panic!("{e}"));
    }
}

#[test]
fn dst_50_seeds_dynamic_partial_adapter() {
    for seed in 1001..=1050u64 {
        run_seeded_dst(seed, 80, SoundnessMode::DynamicPartial).unwrap_or_else(|e| panic!("{e}"));
    }
}

/// Verifies `SqliteStore` obeys ALL four Lean 4 `SACE.Memory` theorems in practice:
///   1. `ram_strictly_bounded` (`ram_cache_entries <= cache_cap` across 25 commits on a 100-symbol repo!)
///   2. `incremental_storage_bound` (25 single-symbol commits add ONLY 25 new blobs, NOT 25 * 100 = 2500!)
///   3. `cache_eviction_preserves_durability` (evicted pinned snapshots remain readable from `SQLite`!)
///   4. `no_pin_leak_and_exact_gc` (after tx ends + `gc_sweep`, disk shrinks back to exact 100 blobs + 1 snapshot!)
#[test]
fn sqlite_store_memory_bounds_dedup_and_exact_gc() {
    let adapter = MockAdapter::sound();
    let repo_syms = 100usize;
    let cache_cap = 3usize;
    let num_commits = 25usize;

    let mut syms = BTreeMap::new();
    for i in 0..repo_syms {
        let id = format!("sym_{i}");
        syms.insert(
            id.clone(),
            make_symbol(
                &id,
                &id,
                "val",
                "m1",
                "1.0",
                &MockBody::default(),
                i as u64 + 1,
                None,
            ),
        );
    }
    let mut ctrs = BTreeMap::new();
    ctrs.insert(
        "m1".into(),
        Container::new("m1", "mock", "module", "m1.mock", false),
    );
    let root = Snapshot::from_maps(syms, ctrs);

    let mut store = SqliteStore::open_in_memory(cache_cap).unwrap();
    store.ensure_root(root, "main").unwrap();

    let mut engine = CommitEngine::with_limits(1, 4);
    // Open a long-lived tx pinned to root snapshot BEFORE 25 commits (tests cache eviction + GC pin!)
    let pinned_tx = engine.begin_tx(&mut store, "pinned-agent", "main").unwrap();
    let pinned_snap_id = engine
        .active_tx(pinned_tx)
        .unwrap()
        .base_snapshot_id
        .clone();

    for step in 0..num_commits {
        let tx = engine.begin_tx(&mut store, "worker", "main").unwrap();
        let base_id = engine.active_tx(tx).unwrap().base_snapshot_id.clone();
        let mut sv = store.get_snapshot(&base_id).unwrap().symbols["sym_0"].clone();
        sv.body = format!("body_v{step}");
        engine
            .stage_write(&store, &adapter, tx, sv, BTreeSet::new())
            .unwrap();
        engine.commit(&mut store, &adapter, tx).unwrap();

        let stats = store.stats();
        assert!(
            stats.ram_cache_entries <= cache_cap,
            "RAM cache exceeded hard cap: {} > {}",
            stats.ram_cache_entries,
            cache_cap
        );
    }

    let stats_before_gc = store.stats();
    // Theorem 2 (`incremental_storage_bound`): 100 initial + 25 single-symbol edits = 125 blobs (NOT 2600!)
    assert_eq!(
        stats_before_gc.disk_symbol_blobs,
        repo_syms + num_commits,
        "expected O(k) deduplicated symbol blobs"
    );
    assert_eq!(stats_before_gc.active_pins, 1);

    // Run GC while `pinned_tx` is still open: old intermediate snapshots reclaimed, pinned root SURVIVES!
    let reclaimed1 = store.gc_sweep();
    assert_eq!(reclaimed1, num_commits - 1);
    assert!(store.has_snapshot(&pinned_snap_id));
    assert!(store.get_snapshot(&pinned_snap_id).is_ok());

    // Abort `pinned_tx` and run GC again -> exact reclamation back to 1 snapshot + 100 blobs + 0 pins!
    engine.abort(&mut store, pinned_tx).unwrap();
    let reclaimed2 = store.gc_sweep();
    assert_eq!(reclaimed2, 1);

    let stats_after_gc = store.stats();
    assert_eq!(stats_after_gc.active_pins, 0);
    assert_eq!(stats_after_gc.disk_snapshots, 1);
    assert_eq!(stats_after_gc.disk_symbol_blobs, repo_syms);
    assert!(stats_after_gc.ram_cache_entries <= cache_cap);
}

#[test]
fn lean4_finding_multi_dependency_interaction_skew_caught() {
    let adapter = MockAdapter::sound();
    let mut syms = BTreeMap::new();
    syms.insert(
        "f".into(),
        make_symbol("f", "f", "val", "m1", "1.0", &MockBody::default(), 1, None),
    );
    syms.insert(
        "k".into(),
        make_symbol("k", "k", "val", "m1", "1.0", &MockBody::default(), 2, None),
    );
    let mut g_body = MockBody::default();
    g_body.expected_contracts.insert("f".into(), "1.0".into());
    g_body.expected_contracts.insert("k".into(), "1.0".into());
    g_body.pair_compatible = Some(("f".into(), "k".into()));
    syms.insert(
        "g".into(),
        make_symbol("g", "g", "val", "m1", "1.0", &g_body, 3, None),
    );

    let mut ctrs = BTreeMap::new();
    ctrs.insert(
        "m1".into(),
        Container::new("m1", "mock", "module", "m1.mock", true),
    );

    let (mut store, _) = MemoryStore::init_with_root(Snapshot::from_maps(syms, ctrs), "main");
    let mut engine = CommitEngine::new(1);

    let tx_a = engine.begin_tx(&mut store, "agent-A", "main").unwrap();
    let tx_b = engine.begin_tx(&mut store, "agent-B", "main").unwrap();

    let base_a = store
        .get_snapshot(&engine.active_tx(tx_a).unwrap().base_snapshot_id)
        .unwrap();
    let mut f_new = base_a.symbols["f"].clone();
    f_new.contract = Contract::new("mock", "1.A");
    engine
        .stage_write(&store, &adapter, tx_a, f_new, BTreeSet::new())
        .unwrap();

    let base_b = store
        .get_snapshot(&engine.active_tx(tx_b).unwrap().base_snapshot_id)
        .unwrap();
    let mut k_new = base_b.symbols["k"].clone();
    k_new.contract = Contract::new("mock", "1.B");
    engine
        .stage_write(&store, &adapter, tx_b, k_new, BTreeSet::new())
        .unwrap();

    engine
        .commit(&mut store, &adapter, tx_a)
        .expect("A should land cleanly");
    let err = engine
        .commit(&mut store, &adapter, tx_b)
        .expect_err("B must be rejected!");
    assert!(
        matches!(err, CommitError::ValidationFailed(_)),
        "unexpected error: {err:?}"
    );

    let (_, head) = store.head_snapshot("main").unwrap();
    adapter.assert_global_valid(&head).unwrap();
}

#[test]
fn interactive_rebase_tx_resolves_stale_warning_cleanly() {
    let adapter = MockAdapter::sound();
    let mut syms = BTreeMap::new();
    syms.insert(
        "f".into(),
        make_symbol("f", "f", "val", "m1", "1.0", &MockBody::default(), 1, None),
    );
    let mut g_body = MockBody::default();
    g_body.expected_contracts.insert("f".into(), "1.0".into());
    syms.insert(
        "g".into(),
        make_symbol("g", "g", "val", "m1", "1.0", &g_body, 2, None),
    );
    let mut ctrs = BTreeMap::new();
    ctrs.insert(
        "m1".into(),
        Container::new("m1", "mock", "module", "m1.mock", true),
    );

    let (mut store, _) = MemoryStore::init_with_root(Snapshot::from_maps(syms, ctrs), "main");
    let mut engine = CommitEngine::new(1);

    let mut cursor_b = WarningCursor::new(10);
    let (_, snap0) = store.head_snapshot("main").unwrap();
    let read_f: BTreeSet<String> = ["f".to_string()].into_iter().collect();
    cursor_b.on_tool_call(&snap0, &read_f);

    let tx_b = engine.begin_tx(&mut store, "agent-B", "main").unwrap();

    let tx_a = engine.begin_tx(&mut store, "agent-A", "main").unwrap();
    let mut f2 = snap0.symbols["f"].clone();
    f2.contract = Contract::new("mock", "2.0");
    let mut g2 = snap0.symbols["g"].clone();
    let mut gb2 = MockBody::decode(&g2.body);
    gb2.expected_contracts.insert("f".into(), "2.0".into());
    g2.body = gb2.encode();
    engine
        .stage_write(&store, &adapter, tx_a, f2, BTreeSet::new())
        .unwrap();
    engine
        .stage_write(&store, &adapter, tx_a, g2, BTreeSet::new())
        .unwrap();
    engine.commit(&mut store, &adapter, tx_a).unwrap();

    let (_, snap1) = store.head_snapshot("main").unwrap();
    let warn = cursor_b.on_tool_call(&snap1, &BTreeSet::new());
    assert_eq!(warn.shown.len(), 1);
    assert_eq!(warn.shown[0].symbol_id, "f");

    let mut h_body = MockBody::default();
    h_body.expected_contracts.insert("f".into(), "2.0".into());
    let h = make_symbol("h", "h", "val", "m1", "1.0", &h_body, 3, None);
    engine
        .stage_write(&store, &adapter, tx_b, h, BTreeSet::new())
        .unwrap();

    let report = engine.rebase_tx(&mut store, &adapter, tx_b).unwrap();
    assert!(report.conflicting_symbols.is_empty());
    assert!(report.advisory_diagnostics.is_empty());

    engine
        .commit(&mut store, &adapter, tx_b)
        .expect("rebased tx must commit cleanly");
}

#[test]
fn five_way_merge_with_orthogonal_body_and_metadata() {
    let adapter = MockAdapter::sound();
    let mut syms = BTreeMap::new();
    syms.insert(
        "f".into(),
        make_symbol("f", "f", "val", "m1", "1.0", &MockBody::default(), 1, None),
    );
    let mut ctrs = BTreeMap::new();
    ctrs.insert(
        "m1".into(),
        Container::new("m1", "mock", "module", "m1.mock", true),
    );
    ctrs.insert(
        "m2".into(),
        Container::new("m2", "mock", "module", "m2.mock", true),
    );

    let (mut store, root_cid) =
        MemoryStore::init_with_root(Snapshot::from_maps(syms, ctrs), "main");
    for b in ["b1", "b2", "b3", "b4", "b5"] {
        store.cas_ref(b, None, root_cid.clone()).unwrap();
    }
    let mut engine = CommitEngine::new(1);

    let tx1 = engine.begin_tx(&mut store, "a1", "b1").unwrap();
    let mut f1 = store
        .get_snapshot(&engine.active_tx(tx1).unwrap().base_snapshot_id)
        .unwrap()
        .symbols["f"]
        .clone();
    f1.contract = Contract::new("mock", "1.1");
    engine
        .stage_write(&store, &adapter, tx1, f1, BTreeSet::new())
        .unwrap();
    let c1 = engine.commit(&mut store, &adapter, tx1).unwrap().commit_id;

    let tx2 = engine.begin_tx(&mut store, "a2", "b2").unwrap();
    let f2 = store
        .get_snapshot(&engine.active_tx(tx2).unwrap().base_snapshot_id)
        .unwrap()
        .symbols["f"]
        .renamed("f_renamed")
        .moved("m2");
    engine
        .stage_write(
            &store,
            &adapter,
            tx2,
            f2,
            ["m1".into(), "m2".into()].into_iter().collect(),
        )
        .unwrap();
    let c2 = engine.commit(&mut store, &adapter, tx2).unwrap().commit_id;

    let mut extra_cids = Vec::new();
    for (branch, sid, name, ns, rank) in [
        ("b3", "s3", "User", "val", 10),
        ("b4", "s4", "User", "typ", 11),
        ("b5", "s5", "helper", "val", 12),
    ] {
        let tx = engine.begin_tx(&mut store, branch, branch).unwrap();
        let sym = make_symbol(sid, name, ns, "m1", "1.0", &MockBody::default(), rank, None);
        engine
            .stage_write(
                &store,
                &adapter,
                tx,
                sym,
                ["m1".into()].into_iter().collect(),
            )
            .unwrap();
        extra_cids.push(engine.commit(&mut store, &adapter, tx).unwrap().commit_id);
    }

    let all_five = vec![
        c1,
        c2,
        extra_cids[0].clone(),
        extra_cids[1].clone(),
        extra_cids[2].clone(),
    ];
    let outcome = MergeEngine::merge_commits(&store, &adapter, &all_five).unwrap();
    let MergeOutcome::Merged(merged) = outcome else {
        panic!("expected clean 5-way merge, got {outcome:?}");
    };

    let mf = &merged.symbols["f"];
    assert_eq!(mf.contract.surface, "1.1");
    assert_eq!(mf.display_name, "f_renamed");
    assert_eq!(mf.container_id, "m2");
    assert!(merged.symbols["s3"].alive && merged.symbols["s4"].alive && merged.symbols["s5"].alive);
    adapter.assert_global_valid(&merged).unwrap();

    let mut with_root = all_five.clone();
    with_root.push(root_cid);
    assert_eq!(
        MergeEngine::merge_commits(&store, &adapter, &with_root).unwrap(),
        MergeOutcome::Merged(merged)
    );
}

proptest! {
    #[test]
    fn prop_identity_stability_on_rename_and_move(
        body_str in "[a-z0-9_]{1,32}",
        name1 in "[a-z]{1,8}",
        name2 in "[a-z]{1,8}",
        ctr1 in "[a-z]{1,6}",
        ctr2 in "[a-z]{1,6}",
    ) {
        let mut s = make_symbol("sym_1", &name1, "val", &ctr1, "1.0", &MockBody::default(), 1, None);
        s.body = body_str;
        s.rehash();

        let r = s.renamed(&name2);
        prop_assert_eq!(&r.body_hash, &s.body_hash);
        if name1 != name2 {
            prop_assert_ne!(&r.version_hash, &s.version_hash);
        }

        let m = s.moved(&ctr2);
        prop_assert_eq!(&m.body_hash, &s.body_hash);
        if ctr1 != ctr2 {
            prop_assert_ne!(&m.version_hash, &s.version_hash);
        }
    }

    #[test]
    fn prop_warning_cursor_never_duplicates_and_catches_up(
        ops in prop::collection::vec((0u8..3, 0u8..3), 1..40)
    ) {
        let mut syms = BTreeMap::new();
        for name in ["a", "b", "c"] {
            syms.insert(name.into(), make_symbol(name, name, "val", "m1", "1.0", &MockBody::default(), 1, None));
        }
        let mut snap = Snapshot::from_maps(syms, BTreeMap::new());
        let mut cursor = WarningCursor::new(1);
        let mut reported: BTreeSet<(String, String)> = BTreeSet::new();

        for (step, (kind, idx)) in ops.into_iter().enumerate() {
            let sid = ["a", "b", "c"][idx as usize].to_string();
            if kind == 0 {
                let sv = snap.symbols.get_mut(&sid).unwrap();
                sv.body = format!("v{step}");
                sv.rehash();
                snap.compute_id();
            } else {
                let mut reads = BTreeSet::new();
                if kind == 1 {
                    reads.insert(sid);
                }
                let del = cursor.on_tool_call(&snap, &reads);
                for item in del.shown {
                    prop_assert!(reported.insert((item.symbol_id, item.current_version)));
                }
            }
        }
        for _ in 0..4 {
            let del = cursor.on_tool_call(&snap, &BTreeSet::new());
            for item in del.shown {
                prop_assert!(reported.insert((item.symbol_id, item.current_version)));
            }
        }
        for (sid, seen) in cursor.recorded() {
            prop_assert_eq!(seen, &snap.symbols[sid].version_hash);
        }
    }
}

/// `MockAdapter` that records the size of the last `validate_scoped` check set (Issue #73).
struct ScopeProbe {
    inner: MockAdapter,
    last_check_len: std::sync::atomic::AtomicUsize,
}

impl sace_engine::LanguageAdapter for ScopeProbe {
    fn language(&self) -> &str {
        self.inner.language()
    }

    fn soundness_mode(&self) -> SoundnessMode {
        self.inner.soundness_mode()
    }

    fn compute_derived_writes(
        &self,
        snapshot: &Snapshot,
        writes: &BTreeMap<String, sace_model::SymbolVersion>,
    ) -> BTreeMap<String, sace_model::SymbolVersion> {
        self.inner.compute_derived_writes(snapshot, writes)
    }

    fn classify_compat(&self, old: &Contract, new: &Contract) -> sace_engine::CompatClass {
        self.inner.classify_compat(old, new)
    }

    fn impacted(&self, snapshot: &Snapshot, target: &String) -> BTreeSet<String> {
        self.inner.impacted(snapshot, target)
    }

    fn validate_scoped(
        &self,
        overlay: &Snapshot,
        to_check: &BTreeSet<String>,
    ) -> Result<(), Vec<sace_model::Diagnostic>> {
        self.last_check_len
            .store(to_check.len(), std::sync::atomic::Ordering::Relaxed);
        self.inner.validate_scoped(overlay, to_check)
    }

    fn project_container(
        &self,
        snapshot: &Snapshot,
        container_id: &String,
    ) -> Result<sace_model::ProjectedContainer, String> {
        self.inner.project_container(snapshot, container_id)
    }
}

/// 5,000 live symbols in 500 containers (`m0`..`m499`, ten each, `members` in rank order). In
/// every container `s{c}_{i}` calls `s{c}_{i-1}` (contract `1.0`), so `s{c}_9` has no callers.
/// Returns the store with branches `b1`..`b6` all at the root commit.
fn merge_scale_repo() -> MemoryStore {
    let mut syms = BTreeMap::new();
    let mut ctrs = BTreeMap::new();
    for c in 0..500u64 {
        let ctr_id = format!("m{c}");
        let mut ctr = Container::new(&ctr_id, "mock", "module", format!("{ctr_id}.mock"), true);
        for i in 0..10u64 {
            let id = format!("s{c}_{i}");
            let mut body = MockBody::default();
            if i > 0 {
                body.expected_contracts
                    .insert(format!("s{c}_{}", i - 1), "1.0".into());
            }
            syms.insert(
                id.clone(),
                make_symbol(&id, &id, "val", &ctr_id, "1.0", &body, i + 1, None),
            );
            ctr.members.push(id);
        }
        ctr.rehash();
        ctrs.insert(ctr_id, ctr);
    }
    let (mut store, root) = MemoryStore::init_with_root(Snapshot::from_maps(syms, ctrs), "main");
    for b in ["b1", "b2", "b3", "b4", "b5", "b6"] {
        store.cas_ref(b, None, root.clone()).unwrap();
    }
    store
}

/// Commit `edit(base symbol or None)` for `sid` on `branch` as one tx and return its commit id.
fn merge_scale_commit(
    store: &mut MemoryStore,
    adapter: &dyn sace_engine::LanguageAdapter,
    branch: &str,
    sid: &str,
    edit: impl FnOnce(Option<sace_model::SymbolVersion>) -> sace_model::SymbolVersion,
) -> String {
    let mut engine = CommitEngine::new(1);
    let tx = engine.begin_tx(store, branch, branch).unwrap();
    let base = engine.active_tx(tx).unwrap().base_snapshot_id.clone();
    let prev = store.get_snapshot(&base).unwrap().symbols.get(sid).cloned();
    let created = prev.is_none();
    let sv = edit(prev);
    let touched: BTreeSet<String> = if created {
        [sv.container_id.clone()].into_iter().collect()
    } else {
        BTreeSet::new()
    };
    engine.stage_write(store, adapter, tx, sv, touched).unwrap();
    engine.commit(store, adapter, tx).unwrap().commit_id
}

/// Issue #73 scale gate (failing before the fix: the adapter was handed all 5,000 live symbols,
/// and the all-pairs scope loop made 25M comparisons). Two branches each edit ONE body in
/// disjoint containers; the merge must validate only the two edited symbols.
#[test]
fn merge_scale_gate_validates_only_the_affected_set() {
    let adapter = ScopeProbe {
        inner: MockAdapter::sound(),
        last_check_len: std::sync::atomic::AtomicUsize::new(0),
    };
    let mut store = merge_scale_repo();
    let edit_body = |sv: Option<sace_model::SymbolVersion>| {
        let mut sv = sv.unwrap();
        let mut body = MockBody::decode(&sv.body);
        body.locals.insert("tmp".into());
        sv.body = body.encode();
        sv
    };
    let c1 = merge_scale_commit(&mut store, &adapter, "b1", "s0_5", edit_body);
    let c2 = merge_scale_commit(&mut store, &adapter, "b2", "s499_5", edit_body);

    let timer = crate::bench_timer();
    let outcome = MergeEngine::merge_commits(&store, &adapter, &[c1, c2]).unwrap();
    println!("5,000-symbol 2-branch merge_commits: {:?}", timer.elapsed());
    let MergeOutcome::Merged(merged) = outcome else {
        panic!("expected a clean merge, got {outcome:?}");
    };
    let checked = adapter
        .last_check_len
        .load(std::sync::atomic::Ordering::Relaxed);
    assert!(
        checked <= 10,
        "merge validated {checked} symbols; expected only the 2 edited ones"
    );
    assert!(
        MockBody::decode(&merged.symbols["s0_5"].body)
            .locals
            .contains("tmp")
    );
    assert!(
        MockBody::decode(&merged.symbols["s499_5"].body)
            .locals
            .contains("tmp")
    );
    assert_eq!(merged.live_symbols().count(), 5_000);
}

/// Issue #73: with the scoped check, cross-branch scope collisions, dangling refs, and adapter
/// contract breaks on a 5,000-symbol repo still fail the merge as `SemanticConflict`.
#[test]
fn merge_scale_gate_still_rejects_cross_branch_conflicts() {
    let adapter = MockAdapter::sound();
    let mut store = merge_scale_repo();
    let create = |id: &'static str, name: &'static str, ctr: &'static str, body: MockBody| {
        move |_: Option<sace_model::SymbolVersion>| {
            make_symbol(id, name, "val", ctr, "1.0", &body, 100, None)
        }
    };
    let calls = |callee: &str| {
        let mut body = MockBody::default();
        body.expected_contracts.insert(callee.into(), "1.0".into());
        body
    };
    let semantic = |store: &MemoryStore, a: String, b: String| -> String {
        match MergeEngine::merge_commits(store, &adapter, &[a, b]).unwrap() {
            MergeOutcome::Conflicts(c) => match c.as_slice() {
                [sace_engine::MergeConflict::SemanticConflict(diags)] => diags
                    .iter()
                    .map(|d| d.message.clone())
                    .collect::<Vec<_>>()
                    .join("\n"),
                other => panic!("expected one SemanticConflict, got {other:?}"),
            },
            MergeOutcome::Merged(_) => panic!("cross-branch conflict was merged"),
        }
    };

    // Scope collision: both branches create `dup` in `m7`.
    let c1 = merge_scale_commit(
        &mut store,
        &adapter,
        "b1",
        "x1",
        create("x1", "dup", "m7", MockBody::default()),
    );
    let c2 = merge_scale_commit(
        &mut store,
        &adapter,
        "b2",
        "x2",
        create("x2", "dup", "m7", MockBody::default()),
    );
    let msg = semantic(&store, c1, c2);
    assert!(
        msg.contains("cross-branch scope collision on (m7, val, dup)"),
        "{msg}"
    );

    // Dangling ref: b3 deletes the caller-less `s9_9`, b4 adds a call to it.
    let c3 = merge_scale_commit(&mut store, &adapter, "b3", "s9_9", |sv| {
        sv.unwrap().deleted()
    });
    let c4 = merge_scale_commit(
        &mut store,
        &adapter,
        "b4",
        "x4",
        create("x4", "x4", "m3", calls("s9_9")),
    );
    let msg = semantic(&store, c3, c4);
    assert!(msg.contains("cross-branch dangling ref to `s9_9`"), "{msg}");

    // Adapter contract break: b5 bumps `s30_9` to `2.0`, b6 adds a caller expecting `1.0`.
    let c5 = merge_scale_commit(&mut store, &adapter, "b5", "s30_9", |sv| {
        let mut sv = sv.unwrap();
        sv.contract = Contract::new("mock", "2.0");
        sv
    });
    let c6 = merge_scale_commit(
        &mut store,
        &adapter,
        "b6",
        "x6",
        create("x6", "x6", "m40", calls("s30_9")),
    );
    let msg = semantic(&store, c5, c6);
    assert!(msg.contains("contract mismatch calling `s30_9`"), "{msg}");
}

/// DST for zero-copy shared HEAD indexes (issue #74): 30 seeds of random fork / delta commit /
/// `delete_ref` / `gc_sweep` over up to 7 refs of ONE file-backed `SqliteStore`. After every step
/// each ref's indexed reads equal a `MemoryStore` oracle over the same snapshot, `main` is always
/// indexed, and the on-disk bookkeeping holds at most one index per ref-HEAD snapshot and no row
/// under any other key.
#[test]
fn dst_shared_head_indexes_across_random_branch_ops() {
    type Answers = (
        Vec<String>,
        Vec<String>,
        BTreeSet<String>,
        Vec<String>,
        Vec<(String, String)>,
        Vec<String>,
    );
    fn answers<S: ObjectStore>(store: &S, sid: &str) -> Answers {
        let ids = |v: Vec<sace_model::SymbolVersion>| {
            v.into_iter().map(|s| s.symbol_id).collect::<Vec<_>>()
        };
        (
            ids(store.search_symbols_in_snapshot(sid, "s1", 100).unwrap()),
            ids(store
                .search_symbols_in_snapshot(sid, "renamed", 100)
                .unwrap()),
            store.reverse_callers_in_snapshot(sid, "s0").unwrap(),
            store
                .list_containers_in_snapshot(sid, "")
                .unwrap()
                .into_iter()
                .map(|c| c.path_meta)
                .collect(),
            store
                .container_members_in_snapshot(sid, "m1")
                .unwrap()
                .into_iter()
                .map(|s| (s.symbol_id, s.body))
                .collect(),
            ids(store.grep_in_snapshot(sid, "body_v", 100).unwrap()),
        )
    }

    let adapter = MockAdapter::sound();
    for seed in 1..=30u64 {
        let mut syms = BTreeMap::new();
        let mut ctrs = BTreeMap::new();
        for c in 0..3u64 {
            let cid = format!("m{c}");
            ctrs.insert(
                cid.clone(),
                Container::new(cid.clone(), "mock", "module", format!("{cid}.mock"), false),
            );
            for k in 0..10u64 {
                let i = c * 10 + k;
                let id = format!("s{i}");
                let mut body = MockBody::default();
                if i % 4 == 1 {
                    body.expected_contracts.insert("s0".into(), "1.0".into());
                }
                syms.insert(
                    id.clone(),
                    make_symbol(&id, &id, "val", &cid, "1.0", &body, i + 1, None),
                );
            }
        }
        let path = std::env::temp_dir().join(format!(
            "sace-dst-shared-head-{}-{seed}.db",
            crate::unique_suffix()
        ));
        let mut store = SqliteStore::open(&path, 4).unwrap();
        store
            .ensure_root(Snapshot::from_maps(syms, ctrs), "main")
            .unwrap();
        let mut engine = CommitEngine::new(1);
        let mut rng = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
        let mut pick = |n: usize| -> usize {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            usize::try_from(rng % u64::try_from(n).unwrap()).unwrap()
        };
        let mut forked = 0usize;
        for step in 0..60usize {
            let refs: Vec<String> = store.list_refs().into_keys().collect();
            let ctx = format!("seed {seed} step {step}");
            match pick(10) {
                0 | 1 if refs.len() < 7 => {
                    let from = store.get_ref(&refs[pick(refs.len())]).unwrap();
                    forked += 1;
                    store.cas_ref(&format!("b{forked}"), None, from).unwrap();
                }
                7 | 8 if refs.len() > 1 => {
                    let victim = refs
                        .iter()
                        .filter(|r| *r != "main")
                        .nth(pick(refs.len() - 1));
                    store.delete_ref(victim.unwrap()).unwrap();
                }
                9 => {
                    store.gc_sweep();
                }
                _ => {
                    let target = &refs[pick(refs.len())];
                    let tx = engine.begin_tx(&mut store, "dst", target).unwrap();
                    let base = engine.active_tx(tx).unwrap().base_snapshot_id.clone();
                    let victim = format!("s{}", 1 + pick(29));
                    let mut sv = store.get_snapshot(&base).unwrap().symbols[&victim].clone();
                    sv.body = format!("body_v{step}_{target}");
                    if pick(3) == 0 {
                        sv.display_name = format!("renamed_{step}_{victim}");
                    }
                    engine
                        .stage_write(&store, &adapter, tx, sv, BTreeSet::new())
                        .unwrap();
                    engine.commit(&mut store, &adapter, tx).unwrap();
                }
            }

            let heads: BTreeMap<String, String> = store
                .list_refs()
                .into_iter()
                .map(|(r, cid)| (r, store.get_commit(&cid).unwrap().snapshot_id))
                .collect();
            for (r, sid) in &heads {
                let snap = store.get_snapshot(sid).unwrap();
                let (oracle, _) = MemoryStore::init_with_root(snap, "main");
                assert_eq!(answers(&store, sid), answers(&oracle, sid), "{ctx} ref {r}");
            }
            let conn = rusqlite::Connection::open(&path).unwrap();
            let synced: Vec<(String, String)> = conn
                .prepare("SELECT ref_name, snapshot_id FROM head_refs_synced")
                .unwrap()
                .query_map([], |r| Ok((r.get(0)?, r.get(1)?)))
                .unwrap()
                .collect::<Result<_, _>>()
                .unwrap();
            // #77: a diverged branch's HEAD is an overlay (`head_overlays`) over a materialized
            // index; every ref HEAD has exactly one index of either kind.
            let overlays: Vec<(String, String)> = conn
                .prepare("SELECT ov_key, snapshot_id FROM head_overlays")
                .unwrap()
                .query_map([], |r| Ok((r.get(0)?, r.get(1)?)))
                .unwrap()
                .collect::<Result<_, _>>()
                .unwrap();
            let indexed: BTreeSet<&String> = synced.iter().map(|(_, s)| s).collect();
            assert_eq!(indexed.len(), synced.len(), "{ctx}: duplicate {synced:?}");
            assert!(
                indexed.iter().all(|s| heads.values().any(|h| h == *s)),
                "{ctx}: orphan index {synced:?}"
            );
            assert!(indexed.contains(&heads["main"]), "{ctx}: main unindexed");
            for h in heads.values() {
                let n = synced
                    .iter()
                    .chain(&overlays)
                    .filter(|(_, s)| s == h)
                    .count();
                assert_eq!(n, 1, "{ctx}: HEAD {h}: {synced:?} {overlays:?}");
            }
            let keys: BTreeSet<&String> = synced.iter().chain(&overlays).map(|(k, _)| k).collect();
            for table in ["head_symbols", "head_bodies_fts_ids", "head_search_fts_ids"] {
                let found: Vec<String> = conn
                    .prepare(&format!("SELECT DISTINCT ref_name FROM {table}"))
                    .unwrap()
                    .query_map([], |r| r.get(0))
                    .unwrap()
                    .collect::<Result<_, _>>()
                    .unwrap();
                assert!(
                    found.iter().all(|k| keys.contains(k)),
                    "{ctx}: {table} leaked {found:?}"
                );
            }
        }
        drop(store);
        for suffix in ["", "-wal", "-shm"] {
            let _ = std::fs::remove_file(format!("{}{suffix}", path.display()));
        }
    }
}

/// Issue #78: a scope collision already present in every parent (a baseline duplicate in a file
/// neither branch touches) no longer blocks a disjoint two-branch merge, through both
/// `merge_commits` and `merge_into_ref`; a duplicate the merge introduces still fails closed.
#[test]
fn merge_tolerates_baseline_scope_collision_but_rejects_new_duplicates() {
    let adapter = MockAdapter::sound();
    let mut syms = BTreeMap::new();
    let mut ctrs = BTreeMap::new();
    for (ctr_id, members) in [
        ("legacy", vec![("dup_a", "dup"), ("dup_b", "dup")]),
        ("dashboard", vec![("dashboard_rows", "dashboardLoaderRows")]),
        ("paired", vec![("paired_row", "pairedRow")]),
    ] {
        let mut ctr = Container::new(ctr_id, "mock", "module", format!("{ctr_id}.mock"), true);
        for (rank, (id, name)) in (1u64..).zip(members) {
            syms.insert(
                id.to_string(),
                make_symbol(
                    id,
                    name,
                    "val",
                    ctr_id,
                    "1.0",
                    &MockBody::default(),
                    rank,
                    None,
                ),
            );
            ctr.members.push(id.to_string());
        }
        ctr.rehash();
        ctrs.insert(ctr_id.to_string(), ctr);
    }
    let (mut store, root) = MemoryStore::init_with_root(Snapshot::from_maps(syms, ctrs), "main");
    for b in ["b1", "b2", "b3", "b4"] {
        store.cas_ref(b, None, root.clone()).unwrap();
    }
    let edit_body = |sv: Option<sace_model::SymbolVersion>| {
        let mut sv = sv.unwrap();
        let mut body = MockBody::decode(&sv.body);
        body.locals.insert("edited".into());
        sv.body = body.encode();
        sv
    };

    // (a) Disjoint edits on two branches merge cleanly despite `legacy`'s baseline duplicate.
    let c1 = merge_scale_commit(&mut store, &adapter, "b1", "dashboard_rows", edit_body);
    let c2 = merge_scale_commit(&mut store, &adapter, "b2", "paired_row", edit_body);
    let outcome = MergeEngine::merge_commits(&store, &adapter, &[c1.clone(), c2.clone()]).unwrap();
    let MergeOutcome::Merged(merged) = outcome else {
        panic!("baseline collision blocked a disjoint merge: {outcome:?}");
    };
    for sid in ["dashboard_rows", "paired_row"] {
        assert!(
            MockBody::decode(&merged.symbols[sid].body)
                .locals
                .contains("edited")
        );
    }
    assert!(merged.symbols["dup_a"].alive && merged.symbols["dup_b"].alive);
    let commit = MergeEngine::merge_into_ref(
        &mut store,
        &adapter,
        &[c1, c2],
        "main",
        "merger",
        &sace_engine::PolicyContext::TrustedImport,
    )
    .unwrap()
    .expect("merge_into_ref over a baseline collision");
    assert_eq!(store.get_ref("main").unwrap(), commit.commit_id);

    // (b) Two branches concurrently adding the same name still fail closed, and only the new
    // pair is reported (never the inherited `legacy` one).
    let create = |id: &'static str| {
        move |_: Option<sace_model::SymbolVersion>| {
            make_symbol(
                id,
                "twin",
                "val",
                "paired",
                "1.0",
                &MockBody::default(),
                50,
                None,
            )
        }
    };
    let c3 = merge_scale_commit(&mut store, &adapter, "b3", "twin_1", create("twin_1"));
    let c4 = merge_scale_commit(&mut store, &adapter, "b4", "twin_2", create("twin_2"));
    match MergeEngine::merge_commits(&store, &adapter, &[c3.clone(), c4.clone()]).unwrap() {
        MergeOutcome::Conflicts(c) => match c.as_slice() {
            [sace_engine::MergeConflict::SemanticConflict(diags)] => {
                assert_eq!(diags.len(), 2, "{diags:?}");
                for d in diags {
                    assert!(
                        d.message
                            .contains("cross-branch scope collision on (paired, val, twin)"),
                        "{d:?}"
                    );
                }
            }
            other => panic!("expected one SemanticConflict, got {other:?}"),
        },
        MergeOutcome::Merged(_) => panic!("a new cross-branch duplicate was merged"),
    }
    assert!(
        MergeEngine::merge_into_ref(
            &mut store,
            &adapter,
            &[c3, c4],
            "main",
            "merger",
            &sace_engine::PolicyContext::TrustedImport
        )
        .unwrap()
        .is_err()
    );
}

/// DST for O(k) overlay HEAD indexes (issue #77): 30 seeds x 60 random storage-level steps over
/// ONE file-backed `SqliteStore` (cache 0, pooled readers): forks, delta commits on `main` and
/// on branches (renames, body / call edits, created / killed / revived / moved symbols,
/// container creation, path renames and deletions), identical edits on `main` and a branch,
/// fast-forwards and resets via full `cas_ref` (overlay HEADs on `main`, orphaned bases),
/// `delete_ref`, `gc_sweep` and reopening the database. After every step each ref's
/// `get_snapshot` equals the model and EVERY read equals a fresh single-ref oracle store built
/// from the model, and the bookkeeping holds: one index per ref HEAD, overlays only over a
/// materialized base, a materialized index off every HEAD only as a base, no leaked rows.
#[test]
fn dst_overlay_head_indexes_match_oracles_on_every_read() {
    use sace_engine::{CommitPins, DeltaCommit, SearchFilter};
    use sace_model::{Commit, DependencyEdge, EdgeKind, SymbolVersion};

    type Heads = BTreeMap<String, (String, Snapshot)>;

    #[derive(Debug, PartialEq, Clone)]
    struct Reads {
        symbols: Vec<Option<SymbolVersion>>,
        batch: BTreeMap<String, String>,
        exact: Vec<Vec<String>>,
        filtered: Vec<String>,
        bm25: Vec<BTreeSet<String>>,
        callers: Vec<BTreeSet<String>>,
        grep: Vec<Vec<String>>,
        collisions: Vec<(bool, bool)>,
        unresolved: Vec<(usize, usize)>,
        containers: Vec<Vec<String>>,
        paths: BTreeSet<String>,
        count: usize,
        members: Vec<Vec<String>>,
        get_containers: Vec<String>,
        by_path: Vec<Option<String>>,
        closure: (Vec<String>, Vec<String>),
        tallies: Vec<sace_engine::ContainerTally>,
        unresolved_edges: Vec<sace_engine::UnresolvedEdge>,
    }

    fn reads(store: &SqliteStore, sid: &str, model: &Snapshot) -> Reads {
        let ids = |v: Vec<SymbolVersion>| v.into_iter().map(|s| s.symbol_id).collect::<Vec<_>>();
        // Every 3rd symbol id (rotating with the snapshot), the created ones and an absent id.
        let phase = usize::from(sid.as_bytes()[0]) % 3;
        let probe_syms: Vec<String> = model
            .symbols
            .keys()
            .enumerate()
            .filter(|(i, id)| i % 3 == phase || id.starts_with('n'))
            .map(|(_, id)| id.clone())
            .chain(["absent".to_string()])
            .collect();
        let probe_ctrs: Vec<String> = (0..6).map(|c| format!("m{c}")).collect();
        let filter = SearchFilter {
            path_prefix: Some("m1".into()),
            kind: Some("function".into()),
            limit: 100,
        };
        let closure = store
            .get_closure_snapshot(sid, &BTreeSet::from(["m0".to_string()]))
            .unwrap();
        Reads {
            symbols: probe_syms
                .iter()
                .map(|id| store.get_symbol_in_snapshot(sid, id).unwrap())
                .collect(),
            batch: store
                .symbol_versions_in_snapshot(sid, &probe_syms.iter().cloned().collect())
                .unwrap(),
            exact: ["s1", "ren", "n_", "S2"]
                .iter()
                .map(|q| ids(store.search_symbols_in_snapshot(sid, q, 100).unwrap()))
                .collect(),
            filtered: ids(store
                .search_symbols_filtered_in_snapshot(sid, "s", &filter)
                .unwrap()),
            bm25: [("renamed", SearchFilter::new(100)), ("s1", filter.clone())]
                .iter()
                .map(|(q, f)| {
                    store
                        .search_symbols_bm25_in_snapshot(sid, q, f)
                        .unwrap()
                        .into_iter()
                        .map(|s| s.symbol.symbol_id)
                        .collect()
                })
                .collect(),
            callers: ["s0", "s1", "n1"]
                .iter()
                .map(|t| store.reverse_callers_in_snapshot(sid, t).unwrap())
                .collect(),
            grep: ["body_v", "v", "call"]
                .iter()
                .map(|p| ids(store.grep_in_snapshot(sid, p, 100).unwrap()))
                .collect(),
            collisions: model
                .live_symbols()
                .filter(|(id, _)| probe_syms.contains(id))
                .map(|(id, sv)| {
                    let key = sv.scope_key();
                    (
                        store
                            .find_scope_collision_in_snapshot(sid, &key, &BTreeSet::new())
                            .unwrap()
                            .is_some(),
                        store
                            .find_scope_collision_in_snapshot(
                                sid,
                                &key,
                                &BTreeSet::from([id.clone()]),
                            )
                            .unwrap()
                            .is_some(),
                    )
                })
                .collect(),
            unresolved: ["ext_1", ""]
                .iter()
                .map(|t| store.unresolved_edge_stats_in_snapshot(sid, t).unwrap())
                .collect(),
            containers: ["", "m1", "moved/"]
                .iter()
                .map(|p| {
                    store
                        .list_containers_in_snapshot(sid, p)
                        .unwrap()
                        .into_iter()
                        .map(|c| c.container_id)
                        .collect()
                })
                .collect(),
            paths: store.container_paths_in_snapshot(sid).unwrap(),
            count: store.container_count_in_snapshot(sid).unwrap(),
            members: probe_ctrs
                .iter()
                .map(|c| ids(store.container_members_in_snapshot(sid, c).unwrap()))
                .collect(),
            get_containers: store
                .get_containers_in_snapshot(sid, &probe_ctrs.iter().cloned().collect())
                .unwrap()
                .into_values()
                .map(|c| c.container_hash)
                .collect(),
            by_path: (0..6)
                .flat_map(|c| [format!("m{c}.mock"), format!("moved/m{c}.mock")])
                .map(|p| store.find_container_by_path_in_snapshot(sid, &p).unwrap())
                .collect(),
            closure: (
                closure.symbols.into_keys().collect(),
                closure.containers.into_keys().collect(),
            ),
            tallies: store.edge_tallies_in_snapshot(sid).unwrap(),
            unresolved_edges: store.unresolved_edges_in_snapshot(sid, "m").unwrap(),
        }
    }

    /// `model` with members / hashes re-derived from its symbols (as a commit would).
    fn sealed(
        mut syms: BTreeMap<String, SymbolVersion>,
        mut ctrs: BTreeMap<String, Container>,
    ) -> Snapshot {
        for sv in syms.values_mut() {
            sv.rehash();
        }
        for c in ctrs.values_mut() {
            c.members = syms
                .values()
                .filter(|s| s.alive && s.container_id == c.container_id)
                .map(|s| s.symbol_id.clone())
                .collect();
            c.rehash();
        }
        Snapshot::from_maps(syms, ctrs)
    }

    fn sym(id: &str, ctr: &str, rank: u64, calls: &[&str], ext: &str) -> SymbolVersion {
        let mut sv = make_symbol(id, id, "val", ctr, "1.0", &MockBody::default(), rank, None);
        sv.body = format!("fn {id}() {{ call {calls:?} }}");
        sv.refs = calls
            .iter()
            .map(|c| DependencyEdge {
                to: (*c).to_string(),
                kind: EdgeKind::Calls,
            })
            .chain(std::iter::once(DependencyEdge {
                to: ext.to_string(),
                kind: EdgeKind::Unresolved,
            }))
            .collect();
        if rank % 4 == 2 {
            sv.kind = "struct".into();
        }
        if rank % 9 == 4 {
            sv.parent_id = Some("s1".into());
        }
        sv
    }

    /// One random content change of `snap` (`step` / `tag` make names and bodies unique).
    fn mutate(
        snap: &Snapshot,
        pick: &mut dyn FnMut(usize) -> usize,
        step: usize,
        tag: &str,
    ) -> Snapshot {
        let mut syms = snap.symbols.clone();
        let mut ctrs = snap.containers.clone();
        let ids: Vec<String> = syms.keys().cloned().collect();
        let cids: Vec<String> = ctrs.keys().cloned().collect();
        let victim = ids[pick(ids.len())].clone();
        let some_ctr = cids[pick(cids.len())].clone();
        match pick(10) {
            0 => {
                let sv = syms.get_mut(&victim).unwrap();
                sv.display_name = format!("renamed_{step}_{tag}");
            }
            1 => {
                let id = format!("n{step}");
                let calls: &[&str] = if pick(2) == 0 { &["s0"] } else { &["s1", "n1"] };
                syms.insert(
                    id.clone(),
                    sym(&id, &some_ctr, 50 + step as u64, calls, "ext_1"),
                );
            }
            2 => syms.get_mut(&victim).unwrap().alive = false,
            3 => syms.get_mut(&victim).unwrap().alive = true,
            4 => syms.get_mut(&victim).unwrap().container_id = some_ctr,
            5 => {
                let c = ctrs.get_mut(&some_ctr).unwrap();
                c.path_meta = if c.path_meta.starts_with("moved/") {
                    format!("{}.mock", c.container_id)
                } else {
                    format!("moved/{}.mock", c.container_id)
                };
            }
            6 if ctrs.len() > 1 => {
                ctrs.remove(&some_ctr);
                for sv in syms.values_mut().filter(|s| s.container_id == some_ctr) {
                    sv.alive = false;
                }
            }
            7 => {
                let cid = format!("m{}", 3 + pick(3));
                ctrs.entry(cid.clone()).or_insert_with(|| {
                    Container::new(cid.clone(), "mock", "module", format!("{cid}.mock"), false)
                });
            }
            8 => {
                let sv = syms.get_mut(&victim).unwrap();
                sv.refs = if sv.refs.iter().any(|e| e.to == "s0") {
                    BTreeSet::from([DependencyEdge {
                        to: "ext_2".into(),
                        kind: EdgeKind::Unresolved,
                    }])
                } else {
                    BTreeSet::from([DependencyEdge {
                        to: "s0".into(),
                        kind: EdgeKind::Calls,
                    }])
                };
                sv.body = format!("fn x() {{ call s0 {step} }}");
            }
            _ => {
                let sv = syms.get_mut(&victim).unwrap();
                sv.body = format!("fn body_v{step}_{tag}() {{}}");
            }
        }
        sealed(syms, ctrs)
    }

    fn commit(
        store: &mut SqliteStore,
        r: &str,
        parent: &str,
        old: &Snapshot,
        new: &Snapshot,
        step: usize,
    ) -> String {
        let delta_symbols: BTreeMap<String, SymbolVersion> = new
            .symbols
            .iter()
            .filter(|(id, sv)| {
                old.symbols.get(*id).map(|o| &o.version_hash) != Some(&sv.version_hash)
            })
            .map(|(id, sv)| (id.clone(), sv.clone()))
            .collect();
        let delta_containers: BTreeMap<String, Container> = new
            .containers
            .iter()
            .filter(|(id, c)| {
                old.containers.get(*id).map(|o| &o.container_hash) != Some(&c.container_hash)
            })
            .map(|(id, c)| (id.clone(), c.clone()))
            .collect();
        let deleted: BTreeSet<String> = old
            .containers
            .keys()
            .filter(|id| !new.containers.contains_key(*id))
            .cloned()
            .collect();
        let c = Commit::new(
            vec![parent.to_string()],
            new.snapshot_id.clone(),
            r,
            step as u64 + 1,
            delta_symbols.keys().cloned().collect(),
        );
        store
            .commit_delta_full(DeltaCommit {
                ref_name: r,
                expected_parent_commit: parent,
                parent_snapshot_id: &old.snapshot_id,
                new_snapshot_id: &new.snapshot_id,
                commit: &c,
                delta_symbols: &delta_symbols,
                delta_containers: &delta_containers,
                deleted_containers: &deleted,
                pins: CommitPins::NONE,
            })
            .unwrap()
    }

    fn check(
        store: &SqliteStore,
        conn: &rusqlite::Connection,
        heads: &Heads,
        oracles: &mut BTreeMap<String, Reads>,
        ctx: &str,
    ) -> usize {
        assert_eq!(
            store.list_refs().into_keys().collect::<Vec<_>>(),
            heads.keys().cloned().collect::<Vec<_>>(),
            "{ctx}"
        );
        let mut checked_sids: BTreeSet<&str> = BTreeSet::new();
        for (r, (cid, snap)) in heads {
            let sid = &snap.snapshot_id;
            assert_eq!(&store.get_ref(r).unwrap(), cid, "{ctx}: {r}");
            // `get_snapshot` and `reads` are pure read-only queries keyed solely by `sid` (the
            // bookkeeping assertions below already verify each distinct HEAD `sid` has exactly one
            // index), so refs sharing `sid` within the same step need not repeat identical reads.
            if !checked_sids.insert(sid.as_str()) {
                continue;
            }
            let got = store.get_snapshot(sid).unwrap();
            assert_eq!(got.symbols, snap.symbols, "{ctx}: {r} get_snapshot");
            assert_eq!(got.containers, snap.containers, "{ctx}: {r} get_snapshot");
            let want = oracles.entry(sid.clone()).or_insert_with(|| {
                let mut o = SqliteStore::open_in_memory(0).unwrap();
                o.ensure_root(snap.clone(), "main").unwrap();
                reads(&o, sid, snap)
            });
            assert_eq!(reads(store, sid, snap), *want, "{ctx}: ref {r}");
        }
        let pairs = |sql: &str| -> Vec<(String, String)> {
            conn.prepare(sql)
                .unwrap()
                .query_map([], |r| Ok((r.get(0)?, r.get(1)?)))
                .unwrap()
                .collect::<Result<_, _>>()
                .unwrap()
        };
        let synced = pairs("SELECT ref_name, snapshot_id FROM head_refs_synced");
        let overlays = pairs("SELECT ov_key, snapshot_id FROM head_overlays");
        let bases: BTreeSet<String> = pairs("SELECT base_key, ov_key FROM head_overlays")
            .into_iter()
            .map(|(b, _)| b)
            .collect();
        let head_sids: BTreeSet<&String> = heads.values().map(|(_, s)| &s.snapshot_id).collect();
        for sid in &head_sids {
            let n = synced
                .iter()
                .chain(&overlays)
                .filter(|(_, s)| s == *sid)
                .count();
            assert_eq!(n, 1, "{ctx}: HEAD {sid}: {synced:?} {overlays:?}");
        }
        for (key, sid) in &synced {
            assert!(
                head_sids.contains(sid) || bases.contains(key),
                "{ctx}: orphan index {key}"
            );
        }
        for b in &bases {
            assert!(
                synced.iter().any(|(k, _)| k == b),
                "{ctx}: overlay base {b} not materialized"
            );
        }
        let keys: BTreeSet<&String> = synced.iter().chain(&overlays).map(|(k, _)| k).collect();
        for (table, col) in [
            ("head_symbols", "ref_name"),
            ("head_containers", "ref_name"),
            ("head_edges", "ref_name"),
            ("head_symbols_fts", "ref_name"),
            ("head_bodies_fts_ids", "ref_name"),
            ("head_search_fts_ids", "ref_name"),
            ("head_unresolved_edges", "ref_name"),
            ("head_overlay_masks", "ov_key"),
        ] {
            let found: Vec<String> = conn
                .prepare(&format!("SELECT DISTINCT {col} FROM {table}"))
                .unwrap()
                .query_map([], |r| r.get(0))
                .unwrap()
                .collect::<Result<_, _>>()
                .unwrap();
            assert!(
                found.iter().all(|k| keys.contains(k)),
                "{ctx}: {table} leaked {found:?}"
            );
        }
        overlays.len()
    }

    /// One independent seed: its own temp database, RNG, store and oracle cache, so seeds can run
    /// concurrently without changing any seed's deterministic trace. Returns its overlay HEADs.
    fn run_seed(seed: u64) -> usize {
        let mut overlay_heads_seen = 0usize;
        let mut syms = BTreeMap::new();
        let mut ctrs = BTreeMap::new();
        for c in 0..3u64 {
            let cid = format!("m{c}");
            ctrs.insert(
                cid.clone(),
                Container::new(cid.clone(), "mock", "module", format!("{cid}.mock"), false),
            );
            for k in 0..8u64 {
                let i = c * 8 + k;
                let id = format!("s{i}");
                let calls: &[&str] = match i % 3 {
                    0 if i > 0 => &["s0"],
                    1 => &["s1"],
                    _ => &[],
                };
                syms.insert(
                    id.clone(),
                    sym(&id, &cid, i + 1, calls, &format!("ext_{}", i % 3)),
                );
            }
        }
        let s0 = sealed(syms, ctrs);
        let path = std::env::temp_dir().join(format!(
            "sace-dst-overlay-{}-{seed}.db",
            crate::unique_suffix()
        ));
        let mut store = SqliteStore::open_with_pool(&path, 0, 2).unwrap();
        let root = store.ensure_root(s0.clone(), "main").unwrap();
        // One read-only inspection connection per seed (the schema exists now), reopened only
        // around the store reopen at step 6: each statement runs in its own autocommit read
        // transaction, so it sees every later commit without reopening the WAL file each step.
        let mut conn = rusqlite::Connection::open(&path).unwrap();
        let mut heads: Heads = BTreeMap::from([("main".to_string(), (root, s0))]);
        let mut oracles: BTreeMap<String, Reads> = BTreeMap::new();
        let mut rng = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
        let mut pick = move |n: usize| -> usize {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            usize::try_from(rng % u64::try_from(n).unwrap()).unwrap()
        };
        let mut forked = 0usize;
        for step in 0..60usize {
            let ctx = format!("seed {seed} step {step}");
            let refs: Vec<String> = heads.keys().cloned().collect();
            let branches: Vec<String> = refs.iter().filter(|r| *r != "main").cloned().collect();
            match pick(16) {
                0..=2 if refs.len() < 8 => {
                    let from = refs[pick(refs.len())].clone();
                    forked += 1;
                    let name = format!("b{forked}");
                    let (cid, snap) = heads[&from].clone();
                    store.cas_ref(&name, None, cid.clone()).unwrap();
                    heads.insert(name, (cid, snap));
                }
                3 | 4 if !branches.is_empty() => {
                    let victim = &branches[pick(branches.len())];
                    store.delete_ref(victim).unwrap();
                    heads.remove(victim);
                }
                5 => {
                    store.gc_sweep();
                }
                6 => {
                    // Close the inspection connection first so the store is the last to close
                    // (WAL checkpoint + cleanup) and the reopen starts cold, as before.
                    drop(conn);
                    drop(store);
                    store = SqliteStore::open_with_pool(&path, 0, 2).unwrap();
                    conn = rusqlite::Connection::open(&path).unwrap();
                }
                7 if !branches.is_empty() => {
                    // Full `cas_ref`: fast-forward a branch to main, or reset main onto a branch
                    // HEAD (main may then sit on an overlay, its old index an orphaned base).
                    let b = branches[pick(branches.len())].clone();
                    let (from, to) = if pick(2) == 0 {
                        ("main".to_string(), b)
                    } else {
                        (b, "main".to_string())
                    };
                    let (cur, _) = heads[&to].clone();
                    let target = heads[&from].clone();
                    store.cas_ref(&to, Some(&cur), target.0.clone()).unwrap();
                    heads.insert(to, target);
                }
                8 if !branches.is_empty() => {
                    // Identical edit on main and a branch at the same snapshot (either order).
                    let b = branches[pick(branches.len())].clone();
                    if heads[&b].1.snapshot_id == heads["main"].1.snapshot_id {
                        let (_, base) = heads["main"].clone();
                        let new = mutate(&base, &mut pick, step, "twin");
                        let order = if pick(2) == 0 {
                            [b.as_str(), "main"]
                        } else {
                            ["main", b.as_str()]
                        };
                        for r in order {
                            let (cur, old) = heads[r].clone();
                            let cid = commit(&mut store, r, &cur, &old, &new, step);
                            heads.insert(r.to_string(), (cid, new.clone()));
                        }
                    }
                }
                _ => {
                    let r = if pick(3) == 0 {
                        "main".to_string()
                    } else {
                        refs[pick(refs.len())].clone()
                    };
                    let (cur, old) = heads[&r].clone();
                    let mut new = mutate(&old, &mut pick, step, &r);
                    for _ in 0..pick(3) {
                        new = mutate(&new, &mut pick, step, &r);
                    }
                    let cid = commit(&mut store, &r, &cur, &old, &new, step);
                    heads.insert(r, (cid, new));
                }
            }
            overlay_heads_seen += check(&store, &conn, &heads, &mut oracles, &ctx);
        }
        drop(conn);
        drop(store);
        for suffix in ["", "-wal", "-shm"] {
            let _ = std::fs::remove_file(format!("{}{suffix}", path.display()));
        }
        overlay_heads_seen
    }

    // The 30 seeds are fully independent; a bounded worker pool pulls them off a shared counter.
    let seeds: Vec<u64> = (1..=30u64).collect();
    let next_seed = std::sync::atomic::AtomicUsize::new(0);
    // Capped at 4: measured scaling flattens past 2-4 workers (8 was slower than 4).
    let workers = std::thread::available_parallelism().map_or(4, |n| n.get().min(4));
    let overlay_heads_seen: usize = std::thread::scope(|scope| {
        let handles: Vec<_> = (0..workers)
            .map(|_| {
                scope.spawn(|| {
                    let mut seen = 0usize;
                    while let Some(&seed) =
                        seeds.get(next_seed.fetch_add(1, std::sync::atomic::Ordering::Relaxed))
                    {
                        seen += run_seed(seed);
                    }
                    seen
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().unwrap_or_else(|e| std::panic::resume_unwind(e)))
            .sum()
    });
    assert!(
        overlay_heads_seen > 100,
        "the DST must exercise overlays: {overlay_heads_seen}"
    );
}
