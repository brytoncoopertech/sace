//! #281: `CommitEngine::tx_overlay_containers` overlays the base slice IN PLACE instead of
//! cloning it. It must return exactly the snapshot the cloning overlay (`apply_overlay_full`
//! over the same slice) returns: edits, moves across containers, tombstones, created and
//! deleted containers and order-touched containers included.

#![allow(
    clippy::expect_used,
    reason = "integration-test helpers: a failed setup step IS a test failure"
)]

use sace_engine::{
    CommitEngine, ContainerOps, MemoryStore, ObjectStore, TxHandle, UnresolvedRatchet,
    apply_overlay_full,
};
use sace_model::{Container, Contract, Snapshot, SymbolVersion};
use std::collections::{BTreeMap, BTreeSet};

fn symbol(id: &str, container: &str, body: &str, order_rank: u64) -> SymbolVersion {
    let mut sv = SymbolVersion {
        symbol_id: id.into(),
        alive: true,
        language: "test".into(),
        kind: "function".into(),
        display_name: id.into(),
        namespace: "value".into(),
        container_id: container.into(),
        parent_id: None,
        visibility: "pub".into(),
        body: body.into(),
        doc: String::new(),
        contract: Contract::new("test", body),
        refs: BTreeSet::new(),
        order_rank,
        body_hash: String::new(),
        version_hash: String::new(),
        body_commit: "c0".into(),
        meta_commit: "c0".into(),
        last_commit: "c0".into(),
        sym_ver: 3,
        source_line: None,
    };
    sv.rehash();
    sv
}

fn base() -> Snapshot {
    let symbols = [
        symbol("a1", "ctr_a", "fn a1() {}", 1),
        symbol("a2", "ctr_a", "fn a2() {}", 2),
        symbol("b1", "ctr_b", "fn b1() {}", 1),
        symbol("d1", "ctr_d", "fn d1() {}", 1),
        symbol("e1", "ctr_e", "fn e1() {}", 1),
    ];
    let mut containers = BTreeMap::new();
    for (cid, path) in [
        ("ctr_a", "src/a.rs"),
        ("ctr_b", "src/b.rs"),
        ("ctr_d", "src/d.rs"),
        ("ctr_e", "src/e.rs"),
    ] {
        let mut ctr = Container::new(cid, "test", "module", path, false);
        ctr.members = symbols
            .iter()
            .filter(|sv| sv.container_id == cid)
            .map(|sv| sv.symbol_id.clone())
            .collect();
        ctr.rehash();
        containers.insert(cid.to_string(), ctr);
    }
    Snapshot::from_maps(
        symbols
            .into_iter()
            .map(|sv| (sv.symbol_id.clone(), sv))
            .collect(),
        containers,
    )
}

#[test]
fn in_place_tx_overlay_matches_the_cloning_overlay() {
    let base = base();
    let base_snapshot_id = base.snapshot_id.clone();
    let (store, base_commit) = MemoryStore::init_with_root(base.clone(), "main");

    let mut writes = BTreeMap::new();
    let mut edited = base.symbols["a1"].clone();
    edited.body = "fn a1() { 1 }".into();
    edited.rehash();
    writes.insert("a1".to_string(), edited);
    let moved = base.symbols["a2"].moved("ctr_c");
    writes.insert("a2".to_string(), moved);
    writes.insert("b1".to_string(), base.symbols["b1"].deleted());
    // Outside the requested slice: must not leak in.
    let mut outside = base.symbols["e1"].clone();
    outside.body = "fn e1() { 2 }".into();
    outside.rehash();
    writes.insert("e1".to_string(), outside);
    let created = Container::new("ctr_c", "test", "module", "src/c.rs", false);
    let tx = TxHandle {
        tx_id: 7,
        agent_id: "agent".into(),
        target_ref: "main".into(),
        base_commit,
        base_snapshot_id: base_snapshot_id.clone(),
        writes,
        order_touched: BTreeSet::from(["ctr_a".to_string(), "ctr_e".to_string()]),
        contract_overrides: BTreeMap::new(),
        container_writes: BTreeMap::from([("ctr_c".to_string(), created)]),
        deleted_containers: BTreeSet::from(["ctr_d".to_string()]),
        container_bases: BTreeMap::new(),
        unresolved_ratchet: UnresolvedRatchet::default(),
    };
    let ids: BTreeSet<String> = ["ctr_a", "ctr_b", "ctr_c", "ctr_d"]
        .into_iter()
        .map(str::to_string)
        .collect();

    let in_place = CommitEngine::tx_overlay_containers(&store, &tx, &ids).expect("overlay");

    // The cloning overlay over the same slice and the same slice of the tx.
    let slice = store
        .get_container_slice(&base_snapshot_id, &ids)
        .expect("slice");
    let writes: BTreeMap<_, _> = tx
        .writes
        .iter()
        .filter(|(sid, sv)| ids.contains(&sv.container_id) || slice.symbols.contains_key(*sid))
        .map(|(sid, sv)| (sid.clone(), sv.clone()))
        .collect();
    let container_writes: BTreeMap<_, _> = tx
        .container_writes
        .iter()
        .filter(|(cid, _)| ids.contains(*cid))
        .map(|(cid, c)| (cid.clone(), c.clone()))
        .collect();
    let deleted: BTreeSet<_> = tx.deleted_containers.intersection(&ids).cloned().collect();
    let order_touched: BTreeSet<_> = tx.order_touched.intersection(&ids).cloned().collect();
    let mut cloned = apply_overlay_full(
        &slice,
        &writes,
        &BTreeMap::new(),
        ContainerOps {
            writes: &container_writes,
            deleted: &deleted,
        },
        &order_touched,
        0,
        None,
    );
    cloned
        .symbols
        .retain(|_, sv| cloned.containers.contains_key(&sv.container_id));

    assert_eq!(in_place, cloned);
    assert!(!in_place.containers.contains_key("ctr_d"));
    assert!(!in_place.symbols.contains_key("e1"));
    assert_eq!(in_place.containers["ctr_c"].members, ["a2"]);
    assert_eq!(in_place.containers["ctr_a"].members, ["a1"]);
    assert_eq!(in_place.symbols["a1"].body, "fn a1() { 1 }");
    assert!(!in_place.symbols["b1"].alive);
}
