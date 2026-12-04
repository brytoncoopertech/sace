//! Verify `CommitEngine::phase1_check_full` computes `ValidationHints { direct_packages_only }`
//! fail-closed and forwards it cleanly through `RouterAdapter`.

#![allow(
    clippy::expect_used,
    reason = "integration-test helpers: a failed setup step IS a test failure"
)]

use sace_engine::{
    CommitEngine, CompatClass, ContainerOps, LanguageAdapter, RouterAdapter, SoundnessMode,
    ValidationHints,
};
use sace_model::{
    Container, ContainerId, Contract, Diagnostic, ProjectedContainer, Snapshot, SymbolId,
    SymbolVersion,
};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Mutex};

struct RecordingAdapter {
    lang: &'static str,
    compat: CompatClass,
    aux: Vec<String>,
    seen: Arc<Mutex<Vec<ValidationHints>>>,
}

impl LanguageAdapter for RecordingAdapter {
    fn language(&self) -> &str {
        self.lang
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

    fn classify_compat(&self, _old: &Contract, _new: &Contract) -> CompatClass {
        self.compat
    }

    fn impacted(&self, _snapshot: &Snapshot, _target: &SymbolId) -> BTreeSet<SymbolId> {
        BTreeSet::new()
    }

    fn validation_auxiliary_files(&self) -> Vec<String> {
        self.aux.clone()
    }

    fn validate_scoped(
        &self,
        _overlay_snapshot: &Snapshot,
        _to_check: &BTreeSet<SymbolId>,
    ) -> Result<(), Vec<Diagnostic>> {
        self.seen
            .lock()
            .expect("lock")
            .push(ValidationHints::default());
        Ok(())
    }

    fn validate_scoped_with_hints(
        &self,
        _overlay_snapshot: &Snapshot,
        _to_check: &BTreeSet<SymbolId>,
        hints: ValidationHints,
    ) -> Result<(), Vec<Diagnostic>> {
        self.seen.lock().expect("lock").push(hints);
        Ok(())
    }

    fn project_container(
        &self,
        _snapshot: &Snapshot,
        _container_id: &ContainerId,
    ) -> Result<ProjectedContainer, String> {
        Ok(ProjectedContainer {
            files: BTreeMap::new(),
            maps: BTreeMap::new(),
        })
    }
}

fn make_symbol(id: &str, name: &str, body: &str, contract: &str, rank: u64) -> SymbolVersion {
    let mut sv = SymbolVersion {
        symbol_id: id.into(),
        alive: true,
        language: "rust".into(),
        kind: "fn".into(),
        display_name: name.into(),
        namespace: "value".into(),
        container_id: "ctr_a".into(),
        parent_id: None,
        visibility: "pub".into(),
        body: body.into(),
        doc: String::new(),
        contract: Contract::new("rust", contract),
        refs: BTreeSet::new(),
        order_rank: rank,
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

fn base_snapshot() -> (Snapshot, SymbolVersion, Container) {
    let mut ctr = Container::new("ctr_a", "rust", "file", "crates/a/src/lib.rs", false);
    ctr.members = vec!["a::f".into()];
    ctr.rehash();
    let sv = make_symbol(
        "a::f",
        "f",
        "pub fn f() -> u32 { 1 }",
        "pub fn f() -> u32",
        1,
    );
    let snap = Snapshot::from_maps(
        BTreeMap::from([(sv.symbol_id.clone(), sv.clone())]),
        BTreeMap::from([(ctr.container_id.clone(), ctr.clone())]),
    );
    (snap, sv, ctr)
}

#[test]
fn phase1_sets_direct_packages_only_only_for_pure_identical_body_edits() {
    let (snap, sv, ctr) = base_snapshot();
    let empty_ctr_writes = BTreeMap::new();
    let empty_deleted = BTreeSet::new();
    let empty_ops = ContainerOps {
        writes: &empty_ctr_writes,
        deleted: &empty_deleted,
    };

    // 1. Pure body-only edit with Identical contract -> direct_packages_only = true through RouterAdapter.
    let seen = Arc::new(Mutex::new(Vec::new()));
    let mut router = RouterAdapter::new();
    router.register(
        "rust",
        Box::new(RecordingAdapter {
            lang: "rust",
            compat: CompatClass::Identical,
            aux: vec!["Cargo.toml".into()],
            seen: Arc::clone(&seen),
        }),
    );
    let mut edited = sv.clone();
    edited.body = "pub fn f() -> u32 { 2 }".into();
    edited.rehash();
    let writes = BTreeMap::from([(edited.symbol_id.clone(), edited)]);
    CommitEngine::phase1_check_full(&router, &snap, &writes, &BTreeSet::new(), empty_ops)
        .expect("body edit passes");
    assert_eq!(
        *seen.lock().expect("lock"),
        vec![ValidationHints {
            direct_packages_only: true,
            ..ValidationHints::default()
        }]
    );

    // 2. Non-Identical contract (even Compatible) -> false.
    let seen_compat = Arc::new(Mutex::new(Vec::new()));
    let mut router_compat = RouterAdapter::new();
    router_compat.register(
        "rust",
        Box::new(RecordingAdapter {
            lang: "rust",
            compat: CompatClass::Compatible,
            aux: Vec::new(),
            seen: Arc::clone(&seen_compat),
        }),
    );
    CommitEngine::phase1_check_full(&router_compat, &snap, &writes, &BTreeSet::new(), empty_ops)
        .expect("compat edit passes");
    assert_eq!(
        *seen_compat.lock().expect("lock"),
        vec![ValidationHints {
            direct_packages_only: false,
            ..ValidationHints::default()
        }]
    );

    // 3. Container imports update (`ops` non-empty) -> false.
    seen.lock().expect("lock").clear();
    let mut ctr_updated = ctr.clone();
    ctr_updated.external_imports.push("use std::fmt;".into());
    ctr_updated.rehash();
    let ctr_writes = BTreeMap::from([(ctr_updated.container_id.clone(), ctr_updated)]);
    let import_ops = ContainerOps {
        writes: &ctr_writes,
        deleted: &empty_deleted,
    };
    CommitEngine::phase1_check_full(&router, &snap, &writes, &BTreeSet::new(), import_ops)
        .expect("import edit passes");
    assert_eq!(
        *seen.lock().expect("lock"),
        vec![ValidationHints {
            direct_packages_only: false,
            ..ValidationHints::default()
        }]
    );

    // 4. `order_touched` non-empty -> false.
    seen.lock().expect("lock").clear();
    CommitEngine::phase1_check_full(
        &router,
        &snap,
        &writes,
        &BTreeSet::from([ctr.container_id.clone()]),
        empty_ops,
    )
    .expect("order edit passes");
    assert_eq!(
        *seen.lock().expect("lock"),
        vec![ValidationHints {
            direct_packages_only: false,
            ..ValidationHints::default()
        }]
    );

    // 5. Newly created symbol -> false.
    seen.lock().expect("lock").clear();
    let fresh = make_symbol(
        "a::g",
        "g",
        "pub fn g() -> u32 { 3 }",
        "pub fn g() -> u32",
        2,
    );
    let create_writes = BTreeMap::from([(fresh.symbol_id.clone(), fresh)]);
    CommitEngine::phase1_check_full(&router, &snap, &create_writes, &BTreeSet::new(), empty_ops)
        .expect("create passes");
    assert_eq!(
        *seen.lock().expect("lock"),
        vec![ValidationHints {
            direct_packages_only: false,
            ..ValidationHints::default()
        }]
    );

    // 6. Deleted symbol -> false.
    seen.lock().expect("lock").clear();
    let del_writes = BTreeMap::from([(sv.symbol_id.clone(), sv.deleted())]);
    CommitEngine::phase1_check_full(&router, &snap, &del_writes, &BTreeSet::new(), empty_ops)
        .expect("delete passes");
    assert_eq!(
        *seen.lock().expect("lock"),
        vec![ValidationHints {
            direct_packages_only: false,
            ..ValidationHints::default()
        }]
    );

    // 7. Mixed-language commit (rust + text, both CompatClass::Identical) -> RouterAdapter must
    // fail closed and pass direct_packages_only = false to each route.
    let mut txt_ctr = Container::new("ctr_txt", "text", "file", "crates/a/assets/data.txt", false);
    txt_ctr.members = vec!["txt::doc".into()];
    txt_ctr.rehash();
    let mut txt_sv = make_symbol("txt::doc", "doc", "hello", "text: document", 1);
    txt_sv.language = "text".into();
    txt_sv.container_id = "ctr_txt".into();
    txt_sv.contract = Contract::new("text", "text: document");
    txt_sv.rehash();
    let mixed_snap = Snapshot::from_maps(
        BTreeMap::from([
            (sv.symbol_id.clone(), sv.clone()),
            (txt_sv.symbol_id.clone(), txt_sv.clone()),
        ]),
        BTreeMap::from([
            (ctr.container_id.clone(), ctr.clone()),
            (txt_ctr.container_id.clone(), txt_ctr),
        ]),
    );
    let rust_seen = Arc::new(Mutex::new(Vec::new()));
    let txt_seen = Arc::new(Mutex::new(Vec::new()));
    let mut mixed_router = RouterAdapter::new();
    mixed_router.register(
        "rust",
        Box::new(RecordingAdapter {
            lang: "rust",
            compat: CompatClass::Identical,
            aux: Vec::new(),
            seen: Arc::clone(&rust_seen),
        }),
    );
    mixed_router.register(
        "text",
        Box::new(RecordingAdapter {
            lang: "text",
            compat: CompatClass::Identical,
            aux: Vec::new(),
            seen: Arc::clone(&txt_seen),
        }),
    );
    let mut txt_edited = txt_sv;
    txt_edited.body = "world".into();
    txt_edited.rehash();
    let mut mixed_writes = writes;
    mixed_writes.insert(txt_edited.symbol_id.clone(), txt_edited);
    CommitEngine::phase1_check_full(
        &mixed_router,
        &mixed_snap,
        &mixed_writes,
        &BTreeSet::new(),
        empty_ops,
    )
    .expect("mixed edit passes");
    assert_eq!(
        *rust_seen.lock().expect("lock"),
        vec![ValidationHints {
            direct_packages_only: false,
            ..ValidationHints::default()
        }]
    );
    assert_eq!(
        *txt_seen.lock().expect("lock"),
        vec![ValidationHints {
            direct_packages_only: false,
            ..ValidationHints::default()
        }]
    );
}

/// #281: interactive checks (`stage_write`, `validate_staged`, used by `preview_tx` and
/// multi-step tools) are marked `advisory` so an adapter may narrow them; `commit`'s Phase 1
/// is never advisory, so it keeps the full check.
#[test]
fn interactive_checks_are_advisory_and_commit_is_not() {
    let (snap, sv, _) = base_snapshot();
    let (mut store, _) = sace_engine::MemoryStore::init_with_root(snap, "main");
    let seen = Arc::new(Mutex::new(Vec::new()));
    let adapter = RecordingAdapter {
        lang: "rust",
        compat: CompatClass::Compatible,
        aux: Vec::new(),
        seen: Arc::clone(&seen),
    };
    let mut engine = CommitEngine::new(2);
    let tx = engine
        .begin_tx(&mut store, "agent", "main")
        .expect("begin_tx");
    let mut edited = sv;
    edited.body = "pub fn f() -> u32 { 2 }".into();
    engine
        .stage_write(&store, &adapter, tx, edited, BTreeSet::new())
        .expect("stage_write");
    let staged: Vec<ValidationHints> = seen.lock().expect("lock").drain(..).collect();
    assert!(
        !staged.is_empty() && staged.iter().all(|h| h.advisory && !h.direct_packages_only),
        "stage_write: {staged:?}"
    );

    engine
        .validate_staged(&store, &adapter, tx)
        .expect("validate_staged");
    let previewed: Vec<ValidationHints> = seen.lock().expect("lock").drain(..).collect();
    assert!(
        !previewed.is_empty() && previewed.iter().all(|h| h.advisory),
        "validate_staged: {previewed:?}"
    );

    engine.commit(&mut store, &adapter, tx).expect("commit");
    let committed: Vec<ValidationHints> = seen.lock().expect("lock").drain(..).collect();
    assert!(
        !committed.is_empty() && committed.iter().all(|h| !h.advisory),
        "commit must run the full (non-advisory) check: {committed:?}"
    );
}
