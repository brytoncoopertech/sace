//! `move_containers` / `plan_move_containers` over an in-process `McpServer`: a toy adapter
//! plans a move (one container renamed, one caller rewritten); the tool stages the whole plan
//! atomically, rolls a failing plan back completely, and dry runs stage nothing.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    reason = "test-crate helpers (not only #[test] fns) abort on setup failure by design; \
              clippy.toml's allow-*-in-tests only covers #[test]/#[cfg(test)] items"
)]

use sace_adapter_md::{MarkdownAdapter, MarkdownOverlay};
use sace_engine::{
    CompatClass, ContainerMoveRequest, ContainerRename, FileRewrite, LanguageAdapter, MemoryStore,
    MovePlan, ObjectStore, RouterAdapter, RuntimePersistenceWarning, SoundnessMode, SymbolRewrite,
};
use sace_mcp::{McpServer, ToolRequest};
use sace_model::{
    Container, ContainerId, Contract, Diagnostic, ProjectedContainer, Snapshot, SymbolId,
    SymbolVersion,
};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

/// Toy language: bodies are opaque text; `plan_move_containers` renames the container and
/// rewrites the one caller `b/User.toy`. A `to_path` containing `bad` plans a rewrite of a
/// symbol that does not exist (AFTER the rename), so staging fails half-way.
struct Toy {
    move_supported: bool,
    /// Every `validate_scoped` call (#281: a move must not run one per staged step).
    validations: Arc<AtomicUsize>,
}

impl LanguageAdapter for Toy {
    fn language(&self) -> &'static str {
        "toy"
    }
    fn soundness_mode(&self) -> SoundnessMode {
        SoundnessMode::StaticSound
    }
    fn compute_derived_writes(
        &self,
        _: &Snapshot,
        _: &BTreeMap<SymbolId, SymbolVersion>,
    ) -> BTreeMap<SymbolId, SymbolVersion> {
        BTreeMap::new()
    }
    fn classify_compat(&self, a: &Contract, b: &Contract) -> CompatClass {
        if a == b {
            CompatClass::Identical
        } else {
            CompatClass::Compatible
        }
    }
    fn impacted(&self, _: &Snapshot, _: &SymbolId) -> BTreeSet<SymbolId> {
        BTreeSet::new()
    }
    fn validate_scoped(&self, _: &Snapshot, _: &BTreeSet<SymbolId>) -> Result<(), Vec<Diagnostic>> {
        self.validations.fetch_add(1, Ordering::SeqCst);
        Ok(())
    }
    fn project_container(
        &self,
        snapshot: &Snapshot,
        cid: &ContainerId,
    ) -> Result<ProjectedContainer, String> {
        let c = snapshot.containers.get(cid).ok_or("no container")?;
        let mut text = c.external_imports.join("\n");
        for sv in snapshot
            .symbols
            .values()
            .filter(|s| s.alive && &s.container_id == cid)
        {
            text.push('\n');
            text.push_str(&sv.body);
        }
        Ok(ProjectedContainer {
            files: BTreeMap::from([(c.path_meta.clone(), text)]),
            maps: BTreeMap::new(),
        })
    }
    fn plan_move_containers(
        &self,
        _snapshot: &Snapshot,
        moves: &[ContainerMoveRequest],
    ) -> Result<MovePlan, String> {
        if !self.move_supported {
            return Err("adapter `toy` does not support plan_move_containers".into());
        }
        let to = moves[0].to_path.clone();
        let mut caller = vec![SymbolRewrite {
            symbol_id: "user".into(),
            body: format!("uses {to}"),
        }];
        if to.contains("bad") {
            caller.push(SymbolRewrite {
                symbol_id: "ghost".into(),
                body: "x".into(),
            });
        }
        Ok(MovePlan {
            container_renames: vec![ContainerRename {
                from_path: moves[0].from_path.clone(),
                to_path: to.clone(),
                external_imports: Some(vec![format!("ns {to}")]),
                symbol_rewrites: vec![SymbolRewrite {
                    symbol_id: "foo".into(),
                    body: "Foo (moved)".into(),
                }],
            }],
            file_rewrites: vec![FileRewrite {
                path: "b/User.toy".into(),
                external_imports: Some(vec![format!("import {to}")]),
                symbol_rewrites: caller,
            }],
            symbol_names: BTreeMap::from([("user".into(), "rewritten_user".into())]),
            runtime_persistence_warnings: vec![RuntimePersistenceWarning {
                symbol: "Foo".into(),
                kind: "toy_persisted".into(),
                reason: "toy".into(),
                suggestion: "toy".into(),
            }],
            ..MovePlan::default()
        })
    }
}

fn symbol(sid: &str, cid: &str, body: &str) -> SymbolVersion {
    let mut sv = SymbolVersion {
        symbol_id: sid.into(),
        alive: true,
        language: "toy".into(),
        kind: "class".into(),
        display_name: sid.into(),
        namespace: "type".into(),
        container_id: cid.into(),
        parent_id: None,
        visibility: "exported".into(),
        body: body.into(),
        doc: String::new(),
        contract: Contract::new("toy", sid),
        refs: BTreeSet::new(),
        order_rank: 1,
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

fn root() -> Snapshot {
    let mut syms = BTreeMap::new();
    let mut ctrs = BTreeMap::new();
    for (cid, path, sid, body) in [
        ("ctr_a", "a/Foo.toy", "foo", "Foo"),
        ("ctr_b", "b/User.toy", "user", "uses a/Foo.toy"),
    ] {
        syms.insert(sid.to_string(), symbol(sid, cid, body));
        let mut c = Container::new(cid, "toy", "module", path, false);
        c.members = vec![sid.into()];
        c.external_imports = vec![format!("ns {path}")];
        c.rehash();
        ctrs.insert(cid.to_string(), c);
    }
    Snapshot::from_maps(syms, ctrs)
}

struct Harness {
    server: McpServer,
    store: MemoryStore,
    adapter: MarkdownOverlay,
    validations: Arc<AtomicUsize>,
}

impl Harness {
    fn new(move_supported: bool) -> Self {
        let validations = Arc::new(AtomicUsize::new(0));
        let mut router = RouterAdapter::new();
        router.register(
            "toy",
            Box::new(Toy {
                move_supported,
                validations: Arc::clone(&validations),
            }),
        );
        let mut snapshot = root();
        snapshot.containers.insert(
            "docs".into(),
            Container::new("docs", "markdown", "document", "README.md", true),
        );
        snapshot.compute_id();
        Self {
            server: McpServer::new(3, 64),
            store: MemoryStore::init_with_root(snapshot, "main").0,
            adapter: MarkdownOverlay::new(Box::new(router), MarkdownAdapter::new()),
            validations,
        }
    }

    fn tool(&mut self, tool: &str, params: Value) -> (bool, Value) {
        let resp = self.server.handle(
            &mut self.store,
            &self.adapter,
            &ToolRequest {
                session_id: "agent".into(),
                tool: tool.into(),
                params,
            },
        );
        (resp.ok, resp.result)
    }

    fn ok(&mut self, tool: &str, params: Value) -> Value {
        let (ok, result) = self.tool(tool, params);
        assert!(ok, "{tool} failed: {result}");
        result
    }

    fn paths(&mut self) -> Vec<String> {
        let mut out: Vec<String> = self.ok("list_containers", json!({}))["containers"]
            .as_array()
            .unwrap()
            .iter()
            .map(|c| c["path"].as_str().unwrap().to_string())
            .collect();
        out.sort();
        out
    }

    fn head_snapshot(&self) -> Snapshot {
        let head = self.store.get_ref("main").unwrap();
        let commit = self.store.get_commit(&head).unwrap();
        self.store.get_snapshot(&commit.snapshot_id).unwrap()
    }
}

fn moves(to: &str) -> Value {
    json!([{ "from_path": "a/Foo.toy", "to_path": to }])
}

#[test]
fn move_containers_stages_the_whole_plan_atomically_and_commits() {
    let mut h = Harness::new(true);
    let tx = h.ok("begin_tx", json!({}))["tx_id"].as_u64().unwrap();

    // Dry runs (explicit flag or the plan_ alias) return the plan and stage nothing.
    let plan = h.ok(
        "plan_move_containers",
        json!({ "tx_id": tx, "moves": moves("c/Foo.toy") }),
    );
    assert_eq!(plan["staged"], json!(false));
    assert_eq!(
        plan["plan"]["container_renames"][0]["to_path"],
        json!("c/Foo.toy")
    );
    assert_eq!(
        plan["plan"]["runtime_persistence_warnings"][0]["kind"],
        json!("toy_persisted")
    );
    let dry = h.ok(
        "move_containers",
        json!({ "tx_id": tx, "moves": moves("c/Foo.toy"), "dry_run": true }),
    );
    assert_eq!(dry["dry_run"], json!(true));

    // A plan that fails half-way rolls back EVERYTHING it staged (the container create too).
    let (ok, err) = h.tool(
        "move_containers",
        json!({ "tx_id": tx, "moves": moves("c/bad.toy") }),
    );
    assert!(!ok, "bad plan must fail: {err}");
    assert!(err.to_string().contains("rolled back"), "{err}");

    let staged = h.ok(
        "move_containers",
        json!({ "tx_id": tx, "moves": moves("c/Foo.toy") }),
    );
    assert_eq!(staged["staged"], json!(true));
    assert_eq!(staged["advisory_diagnostics"], json!([]));
    assert_eq!(
        staged["moved_containers"][0]["moved_symbols"],
        json!(["foo"])
    );
    assert_eq!(
        staged["rewritten_files"][0]["rewritten_symbols"],
        json!(["user"])
    );

    let commit = h.ok("commit", json!({ "tx_id": tx, "message": "move Foo" }));
    assert!(commit.get("commit_id").is_some(), "{commit}");
    assert_eq!(h.paths(), vec!["README.md", "b/User.toy", "c/Foo.toy"]);

    let snap = h.head_snapshot();
    let foo = &snap.symbols["foo"];
    let foo_ctr = &snap.containers[&foo.container_id];
    assert_eq!(
        foo_ctr.path_meta, "c/Foo.toy",
        "symbol id kept, container moved"
    );
    assert_eq!(foo_ctr.external_imports, vec!["ns c/Foo.toy".to_string()]);
    assert_eq!(foo.body, "Foo (moved)");
    assert_eq!(snap.symbols["user"].body, "uses c/Foo.toy");
    assert_eq!(snap.symbols["user"].display_name, "rewritten_user");
    assert_eq!(
        snap.containers["ctr_b"].external_imports,
        vec!["import c/Foo.toy".to_string()]
    );
    assert!(
        !snap.containers.contains_key("ctr_a"),
        "old container deleted"
    );
    assert!(
        !snap.containers.values().any(|c| c.path_meta == "c/bad.toy"),
        "rolled-back create never lands"
    );
}

/// #281: staging a move never runs the adapter's (compiler-backed) check per staged step;
/// `validate: true` checks the finished move exactly once, and `commit` always checks it.
#[test]
fn move_containers_defers_validation_unless_asked() {
    let mut h = Harness::new(true);
    let tx = h.ok("begin_tx", json!({}))["tx_id"].as_u64().unwrap();
    let staged = h.ok(
        "move_containers",
        json!({ "tx_id": tx, "moves": moves("c/Foo.toy") }),
    );
    assert_eq!(staged["validated"], json!(false));
    assert_eq!(staged["advisory_diagnostics"], json!([]));
    assert_eq!(
        h.validations.load(Ordering::SeqCst),
        0,
        "no per-step validate_scoped while staging a move"
    );

    let (ok, err) = h.tool(
        "move_containers",
        json!({ "tx_id": tx, "moves": moves("c/Foo.toy"), "validate": "yes" }),
    );
    assert!(!ok && err.to_string().contains("validate"), "{err}");

    let tx2 = h.ok("begin_tx", json!({}))["tx_id"].as_u64().unwrap();
    let checked = h.ok(
        "move_containers",
        json!({ "tx_id": tx2, "moves": moves("d/Foo.toy"), "validate": true }),
    );
    assert_eq!(checked["validated"], json!(true));
    assert_eq!(checked["advisory_diagnostics"], json!([]));
    assert_eq!(
        h.validations.load(Ordering::SeqCst),
        1,
        "validate: true checks the finished move once"
    );
}

/// `sgp` `move`: `dry_run: true` routes to `plan_move_containers` and stages nothing (the tx
/// stays open); `dry_run: false` (or omitted) stages the whole plan for the same pipeline's commit.
#[test]
fn sgp_move_dry_run_plans_and_a_real_move_commits() {
    let mut h = Harness::new(true);
    let planned = h.ok(
        "sgp",
        json!({ "steps": [{ "op": "move", "moves": moves("c/Foo.toy"), "dry_run": true }] }),
    );
    let plan = &planned["steps"][0]["result"];
    assert_eq!(plan["staged"], json!(false), "{planned}");
    assert_eq!(
        plan["plan"]["container_renames"][0]["to_path"],
        json!("c/Foo.toy")
    );
    assert_eq!(planned["tx_alive"], json!(true), "{planned}");
    let tx = planned["tx_id"].clone();
    let aborted = h.ok(
        "sgp",
        json!({ "tx": { "tx_id": tx }, "steps": [{ "op": "abort" }] }),
    );
    assert_eq!(aborted["tx_alive"], json!(false));
    assert_eq!(h.paths(), vec!["README.md", "a/Foo.toy", "b/User.toy"]);

    let moved = h.ok(
        "sgp",
        json!({ "steps": [
            { "op": "move", "moves": moves("c/Foo.toy"), "dry_run": false },
            { "op": "commit", "message": "move Foo over sgp" },
        ] }),
    );
    assert_eq!(
        moved["steps"][0]["result"]["staged"],
        json!(true),
        "{moved}"
    );
    assert!(
        moved["steps"][1]["result"]["commit_id"].is_string(),
        "{moved}"
    );
    assert_eq!(h.paths(), vec!["README.md", "b/User.toy", "c/Foo.toy"]);
    assert_eq!(h.head_snapshot().symbols["user"].body, "uses c/Foo.toy");
}

#[test]
fn polyglot_move_checks_destinations_owned_by_other_adapters() {
    let mut h = Harness::new(true);
    let tx = h.ok("begin_tx", json!({}))["tx_id"].as_u64().unwrap();
    let (ok, result) = h.tool(
        "plan_move_containers",
        json!({ "tx_id": tx, "moves": moves("README.md") }),
    );
    assert!(!ok, "{result}");
    assert!(
        result
            .to_string()
            .contains("already exists at the target path"),
        "{result}"
    );
}

#[test]
fn move_containers_reports_unsupported_adapters_and_bad_input() {
    let mut h = Harness::new(false);
    let tx = h.ok("begin_tx", json!({}))["tx_id"].as_u64().unwrap();
    let (ok, err) = h.tool(
        "move_containers",
        json!({ "tx_id": tx, "moves": moves("c/Foo.toy") }),
    );
    assert!(!ok);
    assert!(
        err.to_string()
            .contains("does not support plan_move_containers"),
        "{err}"
    );
    let (ok, err) = h.tool("move_containers", json!({ "tx_id": tx, "moves": [] }));
    assert!(!ok);
    assert!(err.to_string().contains("non-empty"), "{err}");
    let (ok, _) = h.tool(
        "move_containers",
        json!({ "tx_id": 999, "moves": moves("c/Foo.toy") }),
    );
    assert!(!ok, "unknown tx");
    let names: Vec<String> = McpServer::tool_schemas()
        .as_array()
        .unwrap()
        .iter()
        .map(|t| t["name"].as_str().unwrap().to_string())
        .collect();
    assert!(names.contains(&"move_containers".to_string()));
    assert!(names.contains(&"plan_move_containers".to_string()));
}
