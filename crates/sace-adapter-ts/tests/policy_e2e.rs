//! #259: `[[policy.forbid_import]]` rules see TypeScript imports, which this adapter keeps as
//! symbols rather than container `external_imports`, both when a write is staged and again at
//! commit; and a denied write is refused before the compiler-backed advisory validation runs.
//! #279: the same holds for a whole-file `write_file` whose new import shifts every sibling's
//! `order_rank`, and an allowed `write_file` validates the finished file exactly once.

#![allow(
    clippy::unwrap_used,
    clippy::panic,
    reason = "test-crate helpers (not only #[test] fns) abort on setup failure by design; \
              clippy.toml's allow-*-in-tests only covers #[test]/#[cfg(test)] items"
)]

use sace_adapter_ts::TsAdapter;
use sace_engine::{
    CommitEngine, CommitError, CompatClass, InMemoryParseError, LanguageAdapter, MemoryStore,
    ParsedSymbol, SoundnessMode, SymbolAnalysis, TxId,
};
use sace_mcp::{McpServer, ToolRequest};
use sace_model::{
    ContainerId, Contract, DependencyEdge, Diagnostic, ForbidImportRule, ProjectedContainer,
    RepoPolicy, Snapshot, SymbolId, SymbolVersion,
};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};

const RULE: &str = "no-node-builtins";

/// Every TypeScript / JavaScript form that names the forbidden `node:util` module.
const FORBIDDEN: &[&str] = &[
    "import { inspect } from 'node:util';",
    "import type { InspectOptions } from \"node:util\";",
    "import 'node:util';",
    "import * as util from 'node:util';",
    "import util = require('node:util');",
    "export { inspect } from 'node:util';",
    "export type { InspectOptions } from 'node:util';",
    "export * from 'node:util';",
    "const util = require('node:util');",
    "const { inspect } = require(`node:util`);",
    "export async function load() {\n  return import('node:util');\n}",
    "type Util = typeof import('node:util');",
];

/// The real TypeScript adapter with a counting, always-green `validate_scoped`, so the policy
/// behavior is independent of an installed `tsgo` / `tsc`.
#[derive(Default)]
struct Counted {
    ts: TsAdapter,
    validations: AtomicUsize,
}

impl Counted {
    fn validations(&self) -> usize {
        self.validations.load(Ordering::Relaxed)
    }
}

impl LanguageAdapter for Counted {
    fn language(&self) -> &str {
        self.ts.language()
    }

    fn soundness_mode(&self) -> SoundnessMode {
        self.ts.soundness_mode()
    }

    fn compute_derived_writes(
        &self,
        snapshot: &Snapshot,
        writes: &BTreeMap<SymbolId, SymbolVersion>,
    ) -> BTreeMap<SymbolId, SymbolVersion> {
        self.ts.compute_derived_writes(snapshot, writes)
    }

    fn classify_compat(&self, old: &Contract, new: &Contract) -> CompatClass {
        self.ts.classify_compat(old, new)
    }

    fn impacted(&self, snapshot: &Snapshot, target: &SymbolId) -> BTreeSet<SymbolId> {
        self.ts.impacted(snapshot, target)
    }

    fn validate_scoped(
        &self,
        _snapshot: &Snapshot,
        _to_check: &BTreeSet<SymbolId>,
    ) -> Result<(), Vec<Diagnostic>> {
        self.validations.fetch_add(1, Ordering::Relaxed);
        Ok(())
    }

    fn project_container(
        &self,
        snapshot: &Snapshot,
        container_id: &ContainerId,
    ) -> Result<ProjectedContainer, String> {
        self.ts.project_container(snapshot, container_id)
    }

    fn analyze_symbol(
        &self,
        snapshot: &Snapshot,
        symbol: &SymbolVersion,
    ) -> Result<(BTreeSet<DependencyEdge>, Contract), String> {
        self.ts.analyze_symbol(snapshot, symbol)
    }

    fn analyze_symbol_with_doc(
        &self,
        snapshot: &Snapshot,
        symbol: &SymbolVersion,
    ) -> Result<SymbolAnalysis, String> {
        self.ts.analyze_symbol_with_doc(snapshot, symbol)
    }

    fn parse_symbol(&self, body: &str) -> Result<ParsedSymbol, String> {
        self.ts.parse_symbol(body)
    }

    fn import_repo(&self, repo_root: &str) -> Result<Snapshot, String> {
        self.ts.import_repo(repo_root)
    }

    fn module_requests(&self, symbol: &SymbolVersion) -> Vec<String> {
        self.ts.module_requests(symbol)
    }

    fn language_for_path(&self, path: &str) -> Option<String> {
        self.ts.language_for_path(path)
    }

    fn import_files(&self, repo_root: &str, rel_paths: &[String]) -> Result<Snapshot, String> {
        self.ts.import_files(repo_root, rel_paths)
    }

    fn parse_in_memory(&self, path: &str, content: &str) -> Result<Snapshot, InMemoryParseError> {
        self.ts.parse_in_memory(path, content)
    }
}

struct Fixture {
    dir: PathBuf,
    adapter: Counted,
    store: MemoryStore,
    engine: CommitEngine,
}

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

fn policy() -> RepoPolicy {
    RepoPolicy {
        forbid_imports: vec![ForbidImportRule {
            id: RULE.into(),
            from: vec!["src/**".into()],
            to: vec!["node:".into(), "child_process".into()],
        }],
        ..RepoPolicy::default()
    }
}

impl Fixture {
    fn new(tag: &str) -> Self {
        let dir = std::env::temp_dir().join(format!(
            "sace-ts-forbid-import-{tag}-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("src")).unwrap();
        std::fs::write(
            dir.join("src/types.ts"),
            "export interface Shape {\n  side: number;\n}\n",
        )
        .unwrap();
        std::fs::write(
            dir.join("src/util.ts"),
            "export function id(x: number): number {\n  return x;\n}\n",
        )
        .unwrap();
        let adapter = Counted::default();
        let snapshot = adapter.import_repo(dir.to_str().unwrap()).unwrap();
        Self {
            dir,
            adapter,
            store: MemoryStore::init_with_root(snapshot, "main").0,
            engine: CommitEngine::new(1),
        }
    }

    fn begin(&mut self) -> TxId {
        self.engine
            .begin_tx(&mut self.store, "agent", "main")
            .unwrap()
    }

    /// A new top-level declaration with `body` in `src/util.ts`, as `create_symbol` builds it.
    fn declaration(&self, id: &str, body: &str) -> SymbolVersion {
        let snapshot = self
            .adapter
            .import_repo(self.dir.to_str().unwrap())
            .unwrap();
        let mut symbol = snapshot
            .live_symbols()
            .find(|(_, symbol)| symbol.display_name == "id")
            .map(|(_, symbol)| symbol.clone())
            .unwrap();
        let parsed = self.adapter.parse_symbol(body).unwrap();
        assert!(parsed.ok, "{body}: {parsed:?}");
        symbol.symbol_id = id.into();
        symbol.body = body.into();
        symbol.kind = parsed.kind.unwrap();
        symbol.namespace = parsed.namespace.unwrap();
        symbol.display_name = parsed.display_name.unwrap();
        symbol.visibility = parsed.visibility.unwrap_or_else(|| "private".into());
        symbol.contract = parsed.contract.unwrap_or_else(|| symbol.contract.clone());
        symbol.order_rank += 1;
        symbol.rehash();
        symbol
    }

    fn create(&mut self, tx: TxId, symbol: SymbolVersion) -> Result<(), CommitError> {
        self.engine
            .stage_create_symbol(&self.store, &self.adapter, tx, symbol, None)
            .map(drop)
    }
}

fn assert_denied(result: Result<impl std::fmt::Debug, CommitError>, body: &str) {
    match result {
        Err(CommitError::PolicyDenied(violation)) => {
            assert_eq!(violation.rule_id, RULE, "{body}: {violation:?}");
            assert_eq!(violation.code, "forbidden_import", "{body}: {violation:?}");
            assert_eq!(violation.path, "src/util.ts", "{body}: {violation:?}");
        }
        other => panic!("{body}: expected a forbid_import denial, got {other:?}"),
    }
}

#[test]
fn module_requests_name_every_import_form_and_skip_shadowed_require() {
    let fixture = Fixture::new("requests");
    for body in FORBIDDEN {
        let symbol = fixture.declaration("probe", body);
        assert_eq!(
            fixture.adapter.module_requests(&symbol),
            vec!["node:util".to_string()],
            "{body}"
        );
    }
    let local = fixture.declaration(
        "local",
        "export function load(require: (id: string) => unknown) {\n  return require('node:util');\n}",
    );
    assert_eq!(
        fixture.adapter.module_requests(&local),
        Vec::<String>::new()
    );
    let relative = fixture.declaration("relative", "import type { Shape } from './types';");
    assert_eq!(fixture.adapter.module_requests(&relative), vec!["./types"]);
}

#[test]
fn forbidden_typescript_imports_are_denied_at_stage_before_validation() {
    let mut fixture = Fixture::new("stage");
    fixture.engine.set_policy(policy());
    for (n, body) in FORBIDDEN.iter().enumerate() {
        let tx = fixture.begin();
        let symbol = fixture.declaration(&format!("sym_forbidden_{n}"), body);
        let before = fixture.adapter.validations();
        assert_denied(fixture.create(tx, symbol), body);
        assert_eq!(
            fixture.adapter.validations(),
            before,
            "{body}: a denied write must not run the advisory checker first"
        );
        let staged = fixture.engine.active_tx(tx).unwrap();
        assert!(staged.writes.is_empty(), "{body}: the denial rolls back");
    }
}

#[test]
fn forbidden_typescript_imports_are_denied_at_commit() {
    let mut fixture = Fixture::new("commit");
    for (n, body) in FORBIDDEN.iter().enumerate() {
        let tx = fixture.begin();
        fixture.engine.set_policy(RepoPolicy::default());
        let symbol = fixture.declaration(&format!("sym_forbidden_{n}"), body);
        fixture.create(tx, symbol).unwrap();
        fixture.engine.set_policy(policy());
        assert_denied(
            fixture
                .engine
                .commit(&mut fixture.store, &fixture.adapter, tx),
            body,
        );
        fixture.engine.abort(&mut fixture.store, tx).unwrap();
    }
}

#[test]
fn allowed_typescript_imports_still_stage_validate_and_commit() {
    let mut fixture = Fixture::new("allowed");
    fixture.engine.set_policy(policy());
    let tx = fixture.begin();
    let symbol = fixture.declaration("sym_allowed", "import type { Shape } from './types';");
    fixture.create(tx, symbol).unwrap();
    assert_eq!(
        fixture.adapter.validations(),
        1,
        "allowed writes still validate"
    );
    fixture
        .engine
        .commit(&mut fixture.store, &fixture.adapter, tx)
        .unwrap();
}

/// `src/encode.ts` (shaped like hono's `src/utils/encode.ts`) with a leading module doc and
/// several top-level declarations: a new first-line import shifts every `order_rank`.
const ENCODE: &str = "/**\n * @module\n * Encode utility.\n */\n\nexport function encodeBase64(buf: ArrayBuffer): string {\n  return String(buf.byteLength);\n}\n\nexport function decodeBase64(str: string): number {\n  return str.length;\n}\n\nexport const encodeBase64Url = (buf: ArrayBuffer): string => encodeBase64(buf);\n\nexport const decodeBase64Url = (str: string): number => decodeBase64(str);\n";

/// An `McpServer` over a checkout whose `sace.toml` holds [`policy`]'s `forbid_import` rule.
struct WriteFileFixture {
    dir: PathBuf,
    adapter: Counted,
    store: MemoryStore,
    server: McpServer,
}

impl Drop for WriteFileFixture {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

impl WriteFileFixture {
    fn new(tag: &str) -> Self {
        let dir = std::env::temp_dir().join(format!(
            "sace-ts-write-file-policy-{tag}-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("src")).unwrap();
        std::fs::write(
            dir.join("sace.toml"),
            format!(
                "[[policy.forbid_import]]\nid = \"{RULE}\"\nfrom = [\"src/**\"]\nto = [\"node:\", \"child_process\"]\n"
            ),
        )
        .unwrap();
        std::fs::write(dir.join("src/encode.ts"), ENCODE).unwrap();
        std::fs::write(
            dir.join("src/types.ts"),
            "export interface Shape {\n  side: number;\n}\n",
        )
        .unwrap();
        let adapter = Counted::default();
        let snapshot = adapter.import_repo(dir.to_str().unwrap()).unwrap();
        Self {
            server: McpServer::with_limits(3, 64, 8, 512).with_repo_root(&dir),
            dir,
            adapter,
            store: MemoryStore::init_with_root(snapshot, "main").0,
        }
    }

    fn tool(&mut self, tool: &str, params: Value) -> (bool, Value) {
        let response = self.server.handle(
            &mut self.store,
            &self.adapter,
            &ToolRequest {
                session_id: "agent".into(),
                tool: tool.into(),
                params,
            },
        );
        (response.ok, response.result)
    }

    fn begin(&mut self) -> u64 {
        let (ok, result) = self.tool("begin_tx", json!({}));
        assert!(ok, "begin_tx: {result}");
        result["tx_id"].as_u64().unwrap()
    }

    /// `write_file` of `src/encode.ts` with `header` prepended to its content.
    fn write_with_header(&mut self, tx: u64, header: &str) -> (bool, Value) {
        self.tool(
            "write_file",
            json!({
                "tx_id": tx,
                "path": "src/encode.ts",
                "content": format!("{header}\n\n{ENCODE}"),
                "overwrite": true,
            }),
        )
    }

    fn staged_writes(&self, tx: u64) -> usize {
        self.server
            .commit_engine()
            .active_tx(tx)
            .unwrap()
            .writes
            .len()
    }
}

#[test]
fn write_file_denies_a_forbidden_import_before_any_checker_run() {
    let mut fixture = WriteFileFixture::new("denied");
    let tx = fixture.begin();
    let (ok, result) = fixture.write_with_header(tx, "import { inspect } from 'node:util';");
    assert!(!ok, "a forbidden import must be refused: {result}");
    assert_eq!(result["code"], json!("policy_denied"), "{result}");
    assert_eq!(
        fixture.adapter.validations(),
        0,
        "a denied write_file must not run the checker on any rank-shifted symbol: {result}"
    );
    assert_eq!(fixture.staged_writes(tx), 0, "the denial restores the tx");
}

#[test]
fn write_file_validates_an_allowed_import_once() {
    let mut fixture = WriteFileFixture::new("allowed");
    let tx = fixture.begin();
    let (ok, result) = fixture.write_with_header(tx, "import type { Shape } from './types';");
    assert!(ok, "an allowed import stages: {result}");
    let import = result["symbols"]
        .as_array()
        .unwrap()
        .iter()
        .find(|symbol| symbol["kind"] == json!("import"))
        .unwrap()["symbol_id"]
        .clone();
    assert!(
        result["created_symbols"]
            .as_array()
            .unwrap()
            .contains(&import),
        "{result}"
    );
    assert_eq!(
        result["reordered_symbols"].as_array().unwrap().len(),
        4,
        "every declaration shifted: {result}"
    );
    assert_eq!(result["advisory_diagnostics"], json!([]), "{result}");
    assert_eq!(
        fixture.adapter.validations(),
        1,
        "the finished file is validated once, not once per staged symbol: {result}"
    );
    let (ok, result) = fixture.tool("commit", json!({ "tx_id": tx }));
    assert!(ok, "commit: {result}");
}
