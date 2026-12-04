//! End-to-end tests for Adapter #3: the real Rust `LanguageAdapter` sidecar
//! (`adapters/rs`, a standalone `syn`-based binary whose `validate_scoped` runs real
//! `cargo check --message-format=json`) driven by the UNCHANGED `sace-engine` and the
//! UNCHANGED in-process `sace-mcp` `McpServer`, including dogfooding on `crates/sace-engine` itself.
//!
//! Plus the validation engines (`SACE_RS_ENGINE`): differential direct-`rustc` vs `cargo check`
//! parity, the warm `rust-analyzer` daemon (stale-diagnostic, crash, budget and orphan checks),
//! and a latency / RSS benchmark of all four engines.

use sace_adapter_stdio::StdioAdapter;
use sace_engine::{CommitEngine, CommitError, CompatClass, LanguageAdapter, SoundnessMode};
use sace_mcp::{McpServer, ToolRequest};
use sace_model::{
    Container, Contract, DependencyEdge, EdgeKind, Snapshot, SymbolId, SymbolVersion,
};
use sace_store_sqlite::SqliteStore;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Stdio};
use std::sync::{Mutex, OnceLock};

fn workspace_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn cargo() -> String {
    std::env::var("CARGO").unwrap_or_else(|_| "cargo".to_string())
}

/// Build `adapters/rs` (its own standalone Cargo workspace, own `target/`) once per test binary.
/// `cargo build` is a no-op when the binary is fresh, so it is never stale.
/// `SACE_RS_ADAPTER_BIN` runs the suite against a prebuilt binary instead (a release build, or an
/// older build to confirm a regression test fails without its fix).
pub(crate) fn adapter_bin() -> PathBuf {
    static BIN: OnceLock<PathBuf> = OnceLock::new();
    BIN.get_or_init(|| {
        if let Some(bin) = std::env::var_os("SACE_RS_ADAPTER_BIN") {
            let bin = PathBuf::from(bin);
            assert!(
                bin.exists(),
                "SACE_RS_ADAPTER_BIN {} missing",
                bin.display()
            );
            return bin;
        }
        let root = workspace_root();
        let manifest = root.join("adapters/rs/Cargo.toml");
        let bin = root
            .join("adapters/rs/target/debug")
            .join(format!("sace-adapter-rs{}", std::env::consts::EXE_SUFFIX));
        let status = sace_host::command(cargo())
            .args(["build", "--quiet", "--manifest-path"])
            .arg(&manifest)
            .env_remove("CARGO_TARGET_DIR")
            .env_remove("CARGO_BUILD_TARGET_DIR")
            .current_dir(root.join("adapters/rs"))
            .status()
            .expect("failed to run cargo build for adapters/rs");
        assert!(
            status.success(),
            "cargo build --manifest-path adapters/rs/Cargo.toml failed"
        );
        assert!(bin.exists(), "missing adapter binary {}", bin.display());
        bin
    })
    .clone()
}

/// Shared persistent `CARGO_TARGET_DIR` for the adapter's scratch `cargo check` runs (separate from
/// the outer workspace `target/debug` so we never wait on the outer cargo's build lock).
pub(crate) fn check_target_dir() -> PathBuf {
    workspace_root().join("target").join("sace-rs-check")
}

fn unique_tmp(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("sace_rs_{tag}_{}", super::unique_suffix()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    fs::canonicalize(&dir).unwrap()
}

fn spawn_rs_adapter(scratch: &Path) -> StdioAdapter {
    let bin = adapter_bin();
    let scratch_s = scratch.to_str().unwrap().to_string();
    let target_s = check_target_dir().to_str().unwrap().to_string();
    StdioAdapter::spawn_with_env(
        "rust",
        SoundnessMode::StaticSound,
        bin.to_str().unwrap(),
        &[],
        &[
            ("SACE_RS_SCRATCH_DIR", &scratch_s),
            ("SACE_RS_TARGET_DIR", &target_s),
        ],
    )
    .expect("spawn Rust adapter sidecar")
}

// ── Fixture crate ───────────────────────────────────────────────────────────────────────────

const CARGO_TOML: &str = r#"[package]
name = "checkout"
version = "0.1.0"
edition = "2021"

[dependencies]
"#;

const LIB_RS: &str = r"//! Tiny checkout crate used by the SACE Rust adapter E2E tests (€ £ ¥ ✓).
#![forbid(unsafe_code)]

pub mod money;
pub mod tax;

pub use money::Money;

/// `cents!(n)` builds a `Money` from integer cents.
macro_rules! cents {
    ($e:expr) => {
        $crate::money::Money::from_cents($e)
    };
}

/// Total for a subtotal in cents, after a 10% discount and tax (€ ✓).
pub fn checkout_total(subtotal: i64) -> Money {
    let base = cents!(subtotal);
    let discounted = tax::apply_discount(base, 0.1);
    let tax_due = tax::calculate_tax(discounted.cents, tax::DEFAULT_RATE);
    discounted.add(tax_due)
}
";

const MONEY_RS: &str = r#"use std::fmt;

pub const CURRENCY: &str = "USD";

/// Money in integer cents — never floats! (€ £ ¥ ✓)
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Money {
    pub cents: i64,
}

impl Money {
    pub fn from_cents(cents: i64) -> Self {
        Money { cents }
    }

    pub fn add(self, other: Money) -> Money {
        Money { cents: self.cents + other.cents }
    }
}

// Rendered like "12.34 USD".
impl fmt::Display for Money {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}.{:02} {}", self.cents / 100, self.cents % 100, CURRENCY)
    }
}

pub trait Priced {
    fn price(&self) -> Money;
}

impl Priced for Money {
    fn price(&self) -> Money {
        *self
    }
}
"#;

const TAX_RS: &str = r"use crate::money::Money;

pub const DEFAULT_RATE: f64 = 0.08;

// Rounds half-up to the nearest cent.
pub fn calculate_tax(amount: i64, rate: f64) -> Money {
    Money::from_cents((amount as f64 * rate).round() as i64)
}

pub fn apply_discount(price: Money, pct: f64) -> Money {
    Money::from_cents((price.cents as f64 * (1.0 - pct)).round() as i64)
}
";

/// Breaking change: `calculate_tax` now takes `Money` instead of `i64` cents.
const TAX_TAKES_MONEY: &str = r"// Rounds half-up to the nearest cent.
pub fn calculate_tax(amount: Money, rate: f64) -> Money {
    Money::from_cents((amount.cents as f64 * rate).round() as i64)
}";

/// `checkout_total` updated for the new `calculate_tax(Money, f64)` signature.
const CHECKOUT_FIXED: &str = r"/// Total for a subtotal in cents, after a 10% discount and tax (€ ✓).
pub fn checkout_total(subtotal: i64) -> Money {
    let base = cents!(subtotal);
    let discounted = tax::apply_discount(base, 0.1);
    let tax_due = tax::calculate_tax(discounted, tax::DEFAULT_RATE);
    discounted.add(tax_due)
}";

/// A stale caller still written against the OLD `i64` signature (the bad call is on line 2).
const STALE_QUICK_QUOTE: &str = r"pub fn quick_quote(amount: i64) -> Money {
    calculate_tax(amount, 0.05)
}";

fn write_fixture_crate(dir: &Path) {
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::write(dir.join("Cargo.toml"), CARGO_TOML).unwrap();
    fs::write(dir.join("src/lib.rs"), LIB_RS).unwrap();
    fs::write(dir.join("src/money.rs"), MONEY_RS).unwrap();
    fs::write(dir.join("src/tax.rs"), TAX_RS).unwrap();
}

fn find_sym<'a>(snap: &'a Snapshot, name: &str) -> &'a SymbolVersion {
    snap.live_symbols()
        .map(|(_, sv)| sv)
        .find(|sv| sv.display_name == name && sv.language == "rust")
        .unwrap_or_else(|| panic!("rust symbol `{name}` not found"))
}

fn ctr_by_path<'a>(snap: &'a Snapshot, path: &str) -> &'a Container {
    snap.containers
        .values()
        .find(|c| c.path_meta == path)
        .unwrap_or_else(|| panic!("container `{path}` not found"))
}

fn has_edge(sv: &SymbolVersion, to: &str, kind: EdgeKind) -> bool {
    sv.refs.contains(&DependencyEdge {
        to: to.to_string(),
        kind,
    })
}

/// Ask the adapter for the exact contract of an item body by importing a scratch crate.
fn contract_of(adapter: &StdioAdapter, body: &str, name: &str) -> Contract {
    let dir = unique_tmp("contract");
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::write(dir.join("src/lib.rs"), format!("{body}\n")).unwrap();
    let snap = adapter.import_repo(dir.to_str().unwrap()).unwrap();
    let contract = find_sym(&snap, name).contract.clone();
    let _ = fs::remove_dir_all(&dir);
    contract
}

/// Verify the projected UTF-8 file is covered by disjoint byte ranges and every leaf range
/// contains the exact symbol body. Split impl parents map the trivia on either side of children.
fn project_all(adapter: &StdioAdapter, snap: &Snapshot, out_dir: &Path) {
    for ctr_id in snap.containers.keys() {
        let proj = adapter.project_container(snap, ctr_id).unwrap();
        for (rel_path, content) in &proj.files {
            let dest = out_dir.join(rel_path);
            fs::create_dir_all(dest.parent().unwrap()).unwrap();
            fs::write(&dest, content).unwrap();
            let bytes = content.as_bytes();
            let mut end = 0;
            let mut mapped = BTreeMap::<&str, usize>::new();
            let parents: BTreeSet<&str> = snap
                .live_symbols()
                .filter(|(_, symbol)| symbol.container_id == *ctr_id)
                .filter_map(|(_, symbol)| symbol.parent_id.as_deref())
                .collect();
            for entry in &proj.maps[rel_path] {
                assert_eq!(entry.start_byte, end, "noncontiguous map in {rel_path}");
                end = entry.end_byte;
                let Some(sid) = entry.symbol_id.as_deref() else {
                    continue;
                };
                *mapped.entry(sid).or_default() += 1;
                if parents.contains(sid) {
                    continue;
                }
                let body = snap.symbols[sid].body.as_bytes();
                let chunk = &bytes[entry.start_byte..entry.end_byte];
                assert_eq!(&chunk[..body.len()], body, "SymbolMap range for {sid}");
                assert!(
                    chunk[body.len()..].iter().all(|b| *b == b'\n'),
                    "SymbolMap tail for {sid}"
                );
            }
            assert_eq!(end, bytes.len(), "map does not cover {rel_path}");
            for (sid, symbol) in snap
                .live_symbols()
                .filter(|(_, symbol)| symbol.container_id == *ctr_id)
            {
                let ranges = mapped[sid.as_str()];
                if parents.contains(sid.as_str()) {
                    assert_eq!(symbol.kind, "impl");
                    assert!(
                        ranges > 1,
                        "impl parent must map around its children: {sid}"
                    );
                } else {
                    assert_eq!(ranges, 1, "expected one range for {sid}");
                }
            }
        }
    }
}

/// Run real `cargo check --message-format=json` on a projected crate; returns rustc error messages.
fn cargo_check_errors(crate_dir: &Path) -> Vec<String> {
    let out = sace_host::command(cargo())
        .args(["check", "--quiet", "--message-format=json"])
        .current_dir(crate_dir)
        .env("CARGO_TARGET_DIR", check_target_dir())
        .env_remove("CARGO_MANIFEST_DIR")
        .output()
        .expect("run cargo check");
    let errors: Vec<String> = String::from_utf8_lossy(&out.stdout)
        .lines()
        .filter_map(|l| serde_json::from_str::<Value>(l).ok())
        .filter(|v| v["reason"] == "compiler-message" && v["message"]["level"] == "error")
        .map(|v| v["message"]["rendered"].as_str().unwrap_or("").to_string())
        .collect();
    if errors.is_empty() {
        assert!(
            out.status.success(),
            "cargo check failed in {}: {}",
            crate_dir.display(),
            String::from_utf8_lossy(&out.stderr)
        );
    }
    errors
}

/// Send raw JSON-RPC lines straight to the adapter binary (for the agent-helper methods that
/// `StdioAdapter` does not expose).
fn raw_calls(requests: &[(&str, Value)]) -> Vec<Value> {
    let mut child = sace_host::command(adapter_bin())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .spawn()
        .expect("spawn adapter");
    let mut stdin = child.stdin.take().unwrap();
    let mut stdout = BufReader::new(child.stdout.take().unwrap());
    let mut out = Vec::new();
    for (i, (method, params)) in requests.iter().enumerate() {
        writeln!(
            stdin,
            "{}",
            json!({ "id": i + 1, "method": method, "params": params })
        )
        .unwrap();
        stdin.flush().unwrap();
        let mut line = String::new();
        stdout.read_line(&mut line).unwrap();
        let resp: Value = serde_json::from_str(&line).unwrap();
        assert_eq!(resp["id"], json!(i + 1));
        assert_eq!(resp["ok"], json!(true), "`{method}` failed: {resp}");
        out.push(resp["result"].clone());
    }
    drop(stdin);
    let _ = child.wait();
    out
}

fn new_rust_fn(
    symbol_id: &str,
    name: &str,
    container_id: &str,
    body: &str,
    contract: Contract,
    refs: BTreeSet<DependencyEdge>,
) -> SymbolVersion {
    let mut sv = SymbolVersion {
        symbol_id: symbol_id.into(),
        alive: true,
        language: "rust".into(),
        kind: "function".into(),
        display_name: name.into(),
        namespace: "value".into(),
        container_id: container_id.into(),
        parent_id: None,
        visibility: "pub".into(),
        body: body.into(),
        doc: String::new(),
        contract,
        refs,
        order_rank: 99,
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

#[test]
fn rust_import_project_roundtrip_and_live_cargo_check() {
    let tmp = unique_tmp("roundtrip");
    let adapter = spawn_rs_adapter(&tmp.join("scratch"));
    assert_eq!(adapter.language(), "rust");
    assert_eq!(adapter.soundness_mode(), SoundnessMode::StaticSound);

    let repo_dir = tmp.join("repo");
    let proj_dir = tmp.join("projected");
    let db_path = tmp.join("sace.db");
    write_fixture_crate(&repo_dir);

    let snap1 = adapter.import_repo(repo_dir.to_str().unwrap()).unwrap();
    assert_eq!(snap1.containers.len(), 3, "lib.rs, money.rs, tax.rs");
    assert!(snap1.symbols.values().all(|sv| sv.language == "rust"));

    // Every hash computed by the Rust sidecar matches `sace-core`'s hashing exactly.
    for sv in snap1.symbols.values() {
        let mut re = sv.clone();
        re.rehash();
        assert_eq!(re.body_hash, sv.body_hash, "body_hash for {}", sv.symbol_id);
        assert_eq!(
            re.version_hash, sv.version_hash,
            "version_hash for {}",
            sv.symbol_id
        );
        assert_eq!(
            re.contract,
            Contract::new("rust", sv.contract.surface.clone()),
            "contract_hash for {}",
            sv.symbol_id
        );
    }
    for c in snap1.containers.values() {
        let mut re = c.clone();
        re.rehash();
        assert_eq!(
            re.container_hash, c.container_hash,
            "container_hash for {}",
            c.path_meta
        );
    }
    let mut recomputed = snap1.clone();
    recomputed.compute_id();
    assert_eq!(
        recomputed.snapshot_id, snap1.snapshot_id,
        "snapshot_id parity"
    );

    // Inner attributes, `//!` docs and `use` items are preserved verbatim per container.
    let lib = ctr_by_path(&snap1, "src/lib.rs");
    let money_ctr = ctr_by_path(&snap1, "src/money.rs");
    let tax_ctr = ctr_by_path(&snap1, "src/tax.rs");
    assert_eq!(
        lib.external_imports,
        vec![
            "//! Tiny checkout crate used by the SACE Rust adapter E2E tests (€ £ ¥ ✓).",
            "#![forbid(unsafe_code)]",
            "pub use money::Money;"
        ]
    );
    assert_eq!(money_ctr.external_imports, vec!["use std::fmt;"]);
    assert_eq!(tax_ctr.external_imports, vec!["use crate::money::Money;"]);
    assert!(
        lib.ordering_sensitive,
        "macro_rules! makes lib.rs textually ordered"
    );

    // dep_order: parent and child modules (side-effect-only: the crate compiles as a unit), then
    // the modules a file `use`s.
    let deps = |c: &Container| -> Vec<(String, bool)> {
        c.dep_order
            .iter()
            .map(|d| {
                (
                    snap1.containers[&d.container_id].path_meta.clone(),
                    d.side_effect_only,
                )
            })
            .collect()
    };
    assert_eq!(
        deps(lib),
        vec![("src/money.rs".into(), true), ("src/tax.rs".into(), true)]
    );
    assert_eq!(
        deps(tax_ctr),
        vec![("src/lib.rs".into(), true), ("src/money.rs".into(), false)]
    );

    // Namespaces, stable impl ids, contracts.
    let money = find_sym(&snap1, "Money");
    let currency = find_sym(&snap1, "CURRENCY");
    let priced = find_sym(&snap1, "Priced");
    let impl_money = find_sym(&snap1, "impl_Money");
    let impl_display = find_sym(&snap1, "impl_Display_for_Money");
    let impl_priced = find_sym(&snap1, "impl_Priced_for_Money");
    let from_cents = find_sym(&snap1, "from_cents");
    let add = find_sym(&snap1, "add");
    let fmt = find_sym(&snap1, "fmt");
    for (child, parent) in [
        (from_cents, impl_money),
        (add, impl_money),
        (fmt, impl_display),
    ] {
        assert_eq!(child.parent_id.as_deref(), Some(parent.symbol_id.as_str()));
    }
    let tax = find_sym(&snap1, "calculate_tax");
    let disc = find_sym(&snap1, "apply_discount");
    let rate = find_sym(&snap1, "DEFAULT_RATE");
    let checkout = find_sym(&snap1, "checkout_total");
    let cents_macro = find_sym(&snap1, "cents");
    let money_mod = find_sym(&snap1, "money");
    assert_eq!(impl_money.symbol_id, "sym_src_money__impl_Money");
    assert_eq!(
        impl_display.symbol_id,
        "sym_src_money__impl_Display_for_Money"
    );
    assert_eq!(tax.symbol_id, "sym_src_tax__calculate_tax");
    for (sv, ns, kind) in [
        (money, "type", "struct"),
        (priced, "type", "trait"),
        (currency, "value", "const"),
        (tax, "value", "function"),
        (impl_money, "impl", "impl"),
        (cents_macro, "macro", "macro"),
        (money_mod, "type", "mod"),
    ] {
        assert_eq!(
            (sv.namespace.as_str(), sv.kind.as_str()),
            (ns, kind),
            "{}",
            sv.display_name
        );
    }
    assert_eq!(
        tax.contract.surface,
        "pub fn calculate_tax(amount: i64, rate: f64) -> Money;"
    );
    assert_eq!(
        money.contract.surface,
        "#[derive(Debug, Clone, Copy, PartialEq, Eq)] pub struct Money { pub cents: i64, }"
    );
    assert_eq!(
        from_cents.contract.surface,
        "pub fn from_cents(cents: i64) -> Self;"
    );
    assert_eq!(
        add.contract.surface,
        "pub fn add(self, other: Money) -> Money;"
    );
    assert_eq!(rate.contract.surface, "pub const DEFAULT_RATE: f64;");
    assert!(
        tax.body.starts_with("// Rounds half-up"),
        "leading comment stays attached"
    );
    assert!(
        money.body.starts_with("/// Money in integer cents"),
        "doc comment stays attached"
    );

    // Intra-crate refs: calls, type refs, value refs, trait impls, macro uses, re-exports.
    assert!(has_edge(tax, &money.symbol_id, EdgeKind::TypeRef));
    assert!(
        has_edge(tax, &from_cents.symbol_id, EdgeKind::Calls),
        "Money::from_cents resolves to the associated function"
    );
    assert!(has_edge(disc, &money.symbol_id, EdgeKind::TypeRef));
    assert!(has_edge(checkout, &tax.symbol_id, EdgeKind::Calls));
    assert!(has_edge(checkout, &disc.symbol_id, EdgeKind::Calls));
    assert!(has_edge(checkout, &rate.symbol_id, EdgeKind::References));
    assert!(
        has_edge(checkout, &money.symbol_id, EdgeKind::TypeRef),
        "via `pub use money::Money`"
    );
    assert!(has_edge(
        checkout,
        &cents_macro.symbol_id,
        EdgeKind::References
    ));
    assert!(has_edge(fmt, &currency.symbol_id, EdgeKind::References));
    assert!(has_edge(
        impl_priced,
        &priced.symbol_id,
        EdgeKind::Implements
    ));
    assert!(has_edge(impl_priced, &money.symbol_id, EdgeKind::TypeRef));
    let impacted_by_money = adapter.impacted(&snap1, &money.symbol_id);
    for sv in [tax, disc, impl_money, impl_display, impl_priced, checkout] {
        assert!(
            impacted_by_money.contains(&sv.symbol_id),
            "{} impacted by Money",
            sv.display_name
        );
    }

    // Persist into a real SQLite WAL store, reopen from disk.
    {
        let mut store = SqliteStore::open(&db_path, 2).unwrap();
        store.ensure_root(snap1.clone(), "main").unwrap();
    }
    let store = SqliteStore::open(&db_path, 2).unwrap();
    let (_, reloaded) = store.head_snapshot("main").unwrap();
    assert_eq!(reloaded.snapshot_id, snap1.snapshot_id);

    // Real `cargo check` through `validate_scoped` on the reloaded snapshot.
    let all_ids: BTreeSet<SymbolId> = reloaded.live_symbols().map(|(id, _)| id.clone()).collect();
    adapter
        .validate_scoped(&reloaded, &all_ids)
        .expect("clean fixture passes cargo check");

    // One-way projection to disk, then re-import: the round-trip oracle.
    project_all(&adapter, &reloaded, &proj_dir);
    fs::write(proj_dir.join("Cargo.toml"), CARGO_TOML).unwrap();
    let projected_tax = fs::read_to_string(proj_dir.join("src/tax.rs")).unwrap();
    assert!(projected_tax.starts_with("use crate::money::Money;\n\npub const DEFAULT_RATE"));
    let snap2 = adapter.import_repo(proj_dir.to_str().unwrap()).unwrap();
    assert_eq!(reloaded.symbols.len(), snap2.symbols.len());
    for (sid, sv1) in &reloaded.symbols {
        let sv2 = &snap2.symbols[sid];
        assert_eq!(
            sv1.body_hash, sv2.body_hash,
            "body_hash round-trip for {sid}"
        );
        assert_eq!(sv1.refs, sv2.refs, "refs round-trip for {sid}");
        assert_eq!(sv1.contract, sv2.contract, "contract round-trip for {sid}");
    }
    assert_eq!(
        reloaded.containers, snap2.containers,
        "containers round-trip"
    );
    assert_eq!(
        reloaded.snapshot_id, snap2.snapshot_id,
        "projection is a fixed point"
    );

    // The projected crate passes real `cargo check` with zero errors.
    let errors = cargo_check_errors(&proj_dir);
    assert!(
        errors.is_empty(),
        "projected crate must compile: {errors:?}"
    );

    // Incremental `import_files` (used by `git_bridge::sync_from_git`) returns exactly the full
    // import's records for the requested file.
    let partial = adapter
        .import_files(repo_dir.to_str().unwrap(), &["src/tax.rs".to_string()])
        .unwrap();
    assert_eq!(
        partial.containers.keys().collect::<Vec<_>>(),
        vec![&tax_ctr.container_id]
    );
    assert_eq!(partial.containers[&tax_ctr.container_id], *tax_ctr);
    for (sid, sv) in &partial.symbols {
        assert_eq!(sv, &snap1.symbols[sid], "import_files record for {sid}");
    }
    assert_eq!(
        partial.symbols.len(),
        snap1
            .symbols
            .values()
            .filter(|s| s.container_id == tax_ctr.container_id)
            .count()
    );

    // Agent helpers: parse_symbol, extract_contract, resolve_and_extract (partial symbol).
    let new_body =
        "pub fn net_price(price: Money) -> Money {\n    apply_discount(price, DEFAULT_RATE)\n}";
    let res = raw_calls(&[
        ("parse_symbol", json!({ "body": new_body })),
        (
            "parse_symbol",
            json!({ "body": "pub fn broken(x: i64 {\n}" }),
        ),
        (
            "extract_contract",
            json!({ "body": TAX_RS.split("\n\n").nth(2).unwrap() }),
        ),
        (
            "resolve_and_extract",
            json!({ "snapshot": snap1, "symbol": { "body": new_body, "container_id": tax_ctr.container_id } }),
        ),
    ]);
    assert_eq!(res[0]["ok"], json!(true));
    assert_eq!(
        (
            &res[0]["kind"],
            &res[0]["namespace"],
            &res[0]["display_name"]
        ),
        (&json!("function"), &json!("value"), &json!("net_price"))
    );
    assert_eq!(
        res[0]["contract"]["surface"],
        "pub fn net_price(price: Money) -> Money;"
    );
    assert_eq!(res[1]["ok"], json!(false));
    assert_eq!(res[1]["syntax_error"]["line"], json!(1));
    assert_eq!(res[2]["contract"], json!(tax.contract));
    let extracted_refs: BTreeSet<DependencyEdge> =
        serde_json::from_value(res[3]["refs"].clone()).unwrap();
    assert!(extracted_refs.contains(&DependencyEdge {
        to: disc.symbol_id.clone(),
        kind: EdgeKind::Calls
    }));
    assert!(extracted_refs.contains(&DependencyEdge {
        to: rate.symbol_id.clone(),
        kind: EdgeKind::References
    }));
    assert!(extracted_refs.contains(&DependencyEdge {
        to: money.symbol_id.clone(),
        kind: EdgeKind::TypeRef
    }));
    assert_eq!(
        res[3]["contract"]["surface"],
        "pub fn net_price(price: Money) -> Money;"
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn rust_concurrent_same_file_edits_and_breaking_signature_skew_caught_by_rustc() {
    let tmp = unique_tmp("concurrent");
    let adapter = spawn_rs_adapter(&tmp.join("scratch"));
    let repo_dir = tmp.join("repo");
    write_fixture_crate(&repo_dir);

    let root_snap = adapter.import_repo(repo_dir.to_str().unwrap()).unwrap();
    let mut store = SqliteStore::open_in_memory(4).unwrap();
    store.ensure_root(root_snap.clone(), "main").unwrap();
    let mut engine = CommitEngine::new(1);

    let tax_id = find_sym(&root_snap, "calculate_tax").symbol_id.clone();
    let disc_id = find_sym(&root_snap, "apply_discount").symbol_id.clone();
    let checkout_id = find_sym(&root_snap, "checkout_total").symbol_id.clone();
    let money_id = find_sym(&root_snap, "Money").symbol_id.clone();
    let tax_ctr = root_snap.symbols[&tax_id].container_id.clone();

    // Part A: two agents concurrently edit two DIFFERENT `pub fn`s in the same file `src/tax.rs`.
    let tx_a = engine.begin_tx(&mut store, "agent-A", "main").unwrap();
    let tx_b = engine.begin_tx(&mut store, "agent-B", "main").unwrap();

    let mut tax_v2 = root_snap.symbols[&tax_id].clone();
    tax_v2.body = "// Rounds half-up to the nearest cent.\npub fn calculate_tax(amount: i64, rate: f64) -> Money {\n    let raw = amount as f64 * rate;\n    Money::from_cents(raw.round() as i64)\n}".into();
    let diags = engine
        .stage_write(&store, &adapter, tx_a, tax_v2, BTreeSet::new())
        .unwrap();
    assert!(
        diags.is_empty(),
        "valid edit has no advisory diagnostics: {diags:?}"
    );

    let mut disc_v2 = root_snap.symbols[&disc_id].clone();
    disc_v2.body = "pub fn apply_discount(price: Money, pct: f64) -> Money {\n    let factor = (1.0 - pct).max(0.0);\n    Money::from_cents((price.cents as f64 * factor).round() as i64)\n}".into();
    let diags = engine
        .stage_write(&store, &adapter, tx_b, disc_v2, BTreeSet::new())
        .unwrap();
    assert!(
        diags.is_empty(),
        "valid edit has no advisory diagnostics: {diags:?}"
    );

    engine
        .commit(&mut store, &adapter, tx_a)
        .expect("Agent A edit in tax.rs lands");
    engine
        .commit(&mut store, &adapter, tx_b)
        .expect("Agent B concurrent edit in tax.rs lands");
    let (_, after_ab) = store.head_snapshot("main").unwrap();
    assert!(
        after_ab.symbols[&tax_id]
            .body
            .contains("let raw = amount as f64 * rate;")
    );
    assert!(
        after_ab.symbols[&disc_id]
            .body
            .contains("let factor = (1.0 - pct).max(0.0);")
    );

    // Part B: Agent C changes `calculate_tax(i64, f64)` to take `Money` (and fixes its caller) while
    // Agent D concurrently adds a caller still written against the old `i64` signature.
    let (_, snap_mid) = store.head_snapshot("main").unwrap();
    let tx_c = engine.begin_tx(&mut store, "agent-C", "main").unwrap();
    let tx_d = engine.begin_tx(&mut store, "agent-D", "main").unwrap();

    let mut tax_break = snap_mid.symbols[&tax_id].clone();
    tax_break.body = TAX_TAKES_MONEY.into();
    tax_break.contract = contract_of(&adapter, TAX_TAKES_MONEY, "calculate_tax");
    assert_eq!(
        tax_break.contract.surface,
        "pub fn calculate_tax(amount: Money, rate: f64) -> Money;"
    );
    assert_eq!(
        adapter.classify_compat(&snap_mid.symbols[&tax_id].contract, &tax_break.contract),
        CompatClass::Breaking
    );
    let mut checkout_fixed = snap_mid.symbols[&checkout_id].clone();
    checkout_fixed.body = CHECKOUT_FIXED.into();
    engine
        .stage_write(&store, &adapter, tx_c, tax_break, BTreeSet::new())
        .unwrap();
    let diags = engine
        .stage_write(&store, &adapter, tx_c, checkout_fixed, BTreeSet::new())
        .unwrap();
    assert!(
        diags.is_empty(),
        "C's signature change + caller fix type-checks: {diags:?}"
    );

    let refs: BTreeSet<DependencyEdge> = [
        DependencyEdge {
            to: tax_id.clone(),
            kind: EdgeKind::Calls,
        },
        DependencyEdge {
            to: money_id.clone(),
            kind: EdgeKind::TypeRef,
        },
    ]
    .into_iter()
    .collect();
    let quick_quote = new_rust_fn(
        "sym_quick_quote",
        "quick_quote",
        &tax_ctr,
        STALE_QUICK_QUOTE,
        contract_of(&adapter, STALE_QUICK_QUOTE, "quick_quote"),
        refs,
    );
    let diags = engine
        .stage_write(
            &store,
            &adapter,
            tx_d,
            quick_quote,
            [tax_ctr.clone()].into_iter().collect(),
        )
        .unwrap();
    assert!(
        diags.is_empty(),
        "stale caller is valid against D's own base: {diags:?}"
    );

    engine
        .commit(&mut store, &adapter, tx_c)
        .expect("Agent C breaking change + caller fix lands");
    let err = engine
        .commit(&mut store, &adapter, tx_d)
        .expect_err("Agent D's stale i64 caller MUST be rejected by rustc");
    match err {
        CommitError::ValidationFailed(diags) => {
            let hit = diags
                .iter()
                .find(|d| d.symbol_id == "sym_quick_quote")
                .unwrap_or_else(|| {
                    panic!("expected diagnostic on sym_quick_quote, got: {diags:?}")
                });
            assert_eq!(
                hit.line, 2,
                "the stale call is on line 2 of quick_quote: {hit:?}"
            );
            assert!(
                hit.message.contains("error[E0308]: mismatched types"),
                "expected rustc E0308, got: {hit:?}"
            );
            assert!(
                hit.message.contains("expected `Money`, found `i64`"),
                "{hit:?}"
            );
            eprintln!(
                "[rs-e2e] Agent D rejected by rustc: {}:{} {}",
                hit.symbol_id, hit.line, hit.message
            );
        }
        other => panic!("expected ValidationFailed from rustc, got: {other:?}"),
    }

    // HEAD is still globally valid and its projection passes real `cargo check`.
    let (_, head) = store.head_snapshot("main").unwrap();
    assert!(!head.symbols.contains_key("sym_quick_quote"));
    let all_ids: BTreeSet<SymbolId> = head.live_symbols().map(|(id, _)| id.clone()).collect();
    adapter
        .validate_scoped(&head, &all_ids)
        .expect("HEAD validates");
    let head_dir = tmp.join("head");
    project_all(&adapter, &head, &head_dir);
    fs::write(head_dir.join("Cargo.toml"), CARGO_TOML).unwrap();
    assert!(cargo_check_errors(&head_dir).is_empty());

    // Part C: syntax errors (fast `syn` path), stale contracts, and rustc name errors, each at
    // an exact `symbol_id:line`.
    let tx_e = engine.begin_tx(&mut store, "agent-E", "main").unwrap();
    let mut broken = head.symbols[&disc_id].clone();
    broken.body = "pub fn apply_discount(price: Money, pct: f64) -> Money {\n    let factor = 1.0 - pct;\n    Money::from_cents((price.cents as f64 * factor).round() as i64\n}".into();
    let diags = engine
        .stage_write(&store, &adapter, tx_e, broken, BTreeSet::new())
        .unwrap();
    assert!(
        diags
            .iter()
            .any(|d| d.symbol_id == disc_id && d.message.starts_with("syntax error")),
        "expected syn syntax error on {disc_id}, got {diags:?}"
    );
    engine.abort(&mut store, tx_e).unwrap();

    let tx_e2 = engine.begin_tx(&mut store, "agent-E2", "main").unwrap();
    let mut broken2 = head.symbols[&disc_id].clone();
    broken2.body = "pub fn apply_discount(price: Money, pct: f64) -> Money {\n    let factor = ;\n    Money::from_cents((price.cents as f64 * factor).round() as i64)\n}".into();
    let diags = engine
        .stage_write(&store, &adapter, tx_e2, broken2, BTreeSet::new())
        .unwrap();
    let d = diags
        .iter()
        .find(|d| d.message.starts_with("syntax error"))
        .unwrap_or_else(|| panic!("expected syn syntax error, got {diags:?}"));
    assert_eq!(
        (d.symbol_id.as_str(), d.line),
        (disc_id.as_str(), 2),
        "{d:?}"
    );
    engine.abort(&mut store, tx_e2).unwrap();

    let tx_f = engine.begin_tx(&mut store, "agent-F", "main").unwrap();
    let mut sneaky = head.symbols[&disc_id].clone();
    sneaky.body = "pub fn apply_discount(price: Money) -> Money {\n    price\n}".into(); // contract NOT updated by the agent
    let diags = engine
        .stage_write(&store, &adapter, tx_f, sneaky, BTreeSet::new())
        .unwrap();
    // `stage_write` re-extracts the contract from the new body, so it can no longer go stale...
    assert!(
        !diags.iter().any(|d| d.message.contains("stale contract")),
        "contract must be re-extracted automatically: {diags:?}"
    );
    let staged = &engine.active_tx(tx_f).unwrap().writes[&disc_id];
    assert_eq!(
        staged.contract.surface,
        "pub fn apply_discount(price: Money) -> Money;"
    );
    // ...and the changed face re-validates every caller still passing `pct`, so rustc rejects it.
    match engine.commit(&mut store, &adapter, tx_f) {
        Err(CommitError::ValidationFailed(diags)) => assert!(
            diags
                .iter()
                .any(|d| d.symbol_id == checkout_id && d.message.contains("E0061")),
            "expected rustc E0061 caller arity diagnostic on {checkout_id}, got {diags:?}"
        ),
        other => panic!("signature change with stale callers must be rejected, got {other:?}"),
    }

    let tx_g = engine.begin_tx(&mut store, "agent-G", "main").unwrap();
    let mut typo = head.symbols[&checkout_id].clone();
    typo.body = CHECKOUT_FIXED.replace("tax::calculate_tax(", "tax::calcualte_tax(");
    let diags = engine
        .stage_write(&store, &adapter, tx_g, typo, BTreeSet::new())
        .unwrap();
    let d = diags
        .iter()
        .find(|d| d.message.contains("E0425"))
        .unwrap_or_else(|| panic!("expected rustc E0425 unresolved name, got {diags:?}"));
    assert_eq!(
        (d.symbol_id.as_str(), d.line),
        (checkout_id.as_str(), 5),
        "{d:?}"
    );
    assert!(
        d.suggestion
            .as_deref()
            .unwrap_or("")
            .contains("calculate_tax"),
        "rustc did-you-mean: {d:?}"
    );
    assert!(matches!(
        engine.commit(&mut store, &adapter, tx_g),
        Err(CommitError::ValidationFailed(_))
    ));

    // The adapter still classifies monolithic impl contracts from older snapshots.
    let impl_c = Contract::new(
        "rust",
        "impl Money { pub fn add(self, other: Money) -> Money; }",
    );
    let grown = Contract::new(
        "rust",
        impl_c.surface.replace(" }", " pub fn zero() -> Self; }"),
    );
    assert_eq!(
        adapter.classify_compat(&impl_c, &grown),
        CompatClass::Compatible
    );
    assert_eq!(
        adapter.classify_compat(&grown, &impl_c),
        CompatClass::Breaking
    );

    let _ = fs::remove_dir_all(&tmp);
}

// ── Dogfooding: SACE on `sace-core` itself ─────────────────────────────────────────────────

fn tree_digest(dir: &Path) -> BTreeMap<String, Vec<u8>> {
    let mut out = BTreeMap::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        for ent in fs::read_dir(&d).unwrap().flatten() {
            let p = ent.path();
            if p.is_dir() {
                stack.push(p);
            } else {
                out.insert(
                    p.strip_prefix(dir).unwrap().to_string_lossy().to_string(),
                    fs::read(&p).unwrap(),
                );
            }
        }
    }
    out
}

struct Mcp<'a> {
    server: McpServer,
    store: SqliteStore,
    adapter: &'a dyn LanguageAdapter,
}

impl Mcp<'_> {
    fn tool(&mut self, tool: &str, params: Value) -> (bool, Value) {
        let resp = self.server.handle(
            &mut self.store,
            self.adapter,
            &ToolRequest {
                session_id: "dogfood-agent".into(),
                tool: tool.into(),
                params,
            },
        );
        (resp.ok, resp.result)
    }

    fn ok(&mut self, tool: &str, params: Value) -> Value {
        let (ok, result) = self.tool(tool, params);
        assert!(ok, "`{tool}` failed: {result}");
        result
    }
}

#[test]
fn rust_dogfood_sace_on_sace_engine_itself() {
    let tmp = unique_tmp("dogfood");
    let adapter = spawn_rs_adapter(&tmp.join("scratch"));
    let engine_dir = workspace_root().join("crates/sace-engine");
    let before = tree_digest(&engine_dir);

    // Import the real `crates/sace-engine/src` of THIS repository (read-only).
    let src_dir = engine_dir.join("src");
    let t0 = super::bench_timer();
    let snap = adapter.import_repo(src_dir.to_str().unwrap()).unwrap();
    let import_ms = t0.elapsed().as_millis();
    let n_syms = snap.live_symbols().count();
    let n_edges: usize = snap.symbols.values().map(|s| s.refs.len()).sum();
    assert!(
        snap.containers.len() >= 7,
        "all sace-engine modules: {}",
        snap.containers.len()
    );
    assert!(n_syms >= 50, "real sace-engine symbol count: {n_syms}");
    assert!(
        snap.symbols.values().all(|s| s.kind != "verbatim_file"),
        "every sace-engine file parses with syn"
    );

    let db_path = tmp.join("dogfood.sace.db");
    let mut store = SqliteStore::open(&db_path, 8).unwrap();
    store.ensure_root(snap.clone(), "main").unwrap();
    let mut mcp = Mcp {
        server: McpServer::new(3, 64),
        store,
        adapter: &adapter,
    };

    // Real Rust symbols are searchable through the unchanged MCP server.
    let mut ids: BTreeMap<&str, String> = BTreeMap::new();
    for (name, kind) in [
        ("CommitEngine", "struct"),
        ("MergeEngine", "struct"),
        ("MemoryStore", "struct"),
        ("WarningCursor", "struct"),
        ("LanguageAdapter", "trait"),
        ("ObjectStore", "trait"),
        ("Clock", "trait"),
        ("CompatClass", "enum"),
        ("apply_overlay", "function"),
    ] {
        let res = mcp.ok("search_symbols", json!({ "query": name }));
        let hit = res["matches"]
            .as_array()
            .unwrap()
            .iter()
            .find(|m| m["name"] == name && m["kind"] == kind)
            .unwrap_or_else(|| panic!("`{name}` ({kind}) not searchable: {res}"));
        ids.insert(name, hit["symbol_id"].as_str().unwrap().to_string());
    }
    assert_eq!(ids["CommitEngine"], "sym_commit__CommitEngine");
    assert!(
        mcp.ok(
            "search_symbols",
            json!({ "query": "impl_ObjectStore_for_MemoryStore" })
        )["matches"]
            .as_array()
            .unwrap()
            .iter()
            .any(|m| m["kind"] == "impl")
    );

    let read = mcp.ok(
        "read_symbol",
        json!({ "symbol_id": ids["CommitEngine"], "include_outline": true }),
    );
    assert!(
        read["symbol"]["body"]
            .as_str()
            .unwrap()
            .contains("pub struct CommitEngine {")
    );
    assert!(!read["container_outline"].as_array().unwrap().is_empty());

    let callers = mcp.ok("callers", json!({ "symbol_id": ids["apply_overlay"] }));
    let caller_ids: BTreeSet<&str> = callers["callers"]
        .as_array()
        .unwrap()
        .iter()
        .map(|c| c["symbol_id"].as_str().unwrap())
        .collect();
    let engine_impl = find_sym(&snap, "impl_CommitEngine");
    let overlay_method = snap
        .live_symbols()
        .map(|(_, symbol)| symbol)
        .find(|symbol| {
            symbol.display_name == "overlay"
                && symbol.parent_id.as_deref() == Some(engine_impl.symbol_id.as_str())
        })
        .expect("CommitEngine::overlay is a child symbol");
    assert!(
        caller_ids.contains(overlay_method.symbol_id.as_str()),
        "callers(apply_overlay) must include CommitEngine::overlay: {caller_ids:?}"
    );
    assert!(!caller_ids.contains(engine_impl.symbol_id.as_str()));
    let impl_mem = &snap.symbols["sym_store__impl_ObjectStore_for_MemoryStore"];
    assert!(has_edge(
        impl_mem,
        &ids["ObjectStore"],
        EdgeKind::Implements
    ));

    // A real edit staged through `sace-mcp` validates cleanly with real `cargo check` on a
    // scratch mirror of sace-engine (zero C deps, fast incremental check).
    let overlay_id = ids["apply_overlay"].clone();
    let tx = mcp.ok("begin_tx", json!({}))["tx_id"].as_u64().unwrap();
    let t1 = super::bench_timer();
    let edit = mcp.ok(
        "replace_in_symbol",
        json!({ "tx_id": tx, "symbol_id": overlay_id, "old": "let mut syms = base.symbols.clone();", "new": "let mut syms = base.symbols.clone(); // dogfood edit" }),
    );
    let stage_ms = t1.elapsed().as_millis();
    assert_eq!(
        edit["advisory_diagnostics"].as_array().unwrap().len(),
        0,
        "valid edit: {edit}"
    );
    let t2 = super::bench_timer();
    mcp.ok("commit", json!({ "tx_id": tx }));
    let commit_ms = t2.elapsed().as_millis();

    // An injected Rust type error is caught by real rustc at the exact symbol line.
    let head_body = mcp.ok("read_symbol", json!({ "symbol_id": overlay_id }))["symbol"]["body"]
        .as_str()
        .unwrap()
        .to_string();
    assert!(head_body.contains("// dogfood edit"));
    let bad_body = head_body.replace(
        "let mut syms = base.symbols.clone();",
        "let mut syms: u64 = base.symbols.clone();",
    );
    let bad_line = bad_body
        .lines()
        .position(|l| l.contains("let mut syms: u64"))
        .unwrap() as u64
        + 1;
    let tx2 = mcp.ok("begin_tx", json!({}))["tx_id"].as_u64().unwrap();
    let t3 = super::bench_timer();
    let staged = mcp.ok(
        "write_symbol",
        json!({ "tx_id": tx2, "symbol_id": overlay_id, "body": bad_body }),
    );
    let bad_stage_ms = t3.elapsed().as_millis();
    let advisory = staged["advisory_diagnostics"].as_array().unwrap();
    let hit = advisory
        .iter()
        .find(|d| {
            d["symbol_id"] == overlay_id.as_str()
                && d["message"].as_str().unwrap().contains("E0308")
        })
        .unwrap_or_else(|| panic!("expected rustc E0308 on {overlay_id}: {staged}"));
    assert_eq!(hit["line"].as_u64().unwrap(), bad_line, "{hit}");
    let (ok, rejected) = mcp.tool("commit", json!({ "tx_id": tx2 }));
    assert!(!ok, "commit with a type error must be rejected: {rejected}");
    assert!(
        rejected["error"]
            .as_str()
            .unwrap()
            .contains("validation failed"),
        "{rejected}"
    );

    // The real repository was never written to.
    assert!(
        tree_digest(&engine_dir) == before,
        "crates/sace-engine must be untouched"
    );

    eprintln!(
        "[rs-e2e] dogfood sace-engine: {n_syms} symbols / {} containers / {n_edges} edges imported in {import_ms} ms; \
         clean edit stage {stage_ms} ms (first cargo check, may be cold), commit {commit_ms} ms (warm), \
         type-error stage {bad_stage_ms} ms; rustc: {}:{} {}",
        snap.containers.len(),
        hit["symbol_id"].as_str().unwrap(),
        hit["line"],
        hit["message"].as_str().unwrap()
    );
    let _ = fs::remove_dir_all(&tmp);
}

// ── Validation engines: direct rustc, warm rust-analyzer, hybrid ────────────────────────────

/// The engine tests spawn rust-analyzer daemons and measure latency: never run two at once.
static ENGINE_TESTS: Mutex<()> = Mutex::new(());

fn engine_test_guard() -> std::sync::MutexGuard<'static, ()> {
    ENGINE_TESTS
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
}

/// One adapter process driven with raw JSON-RPC, so the full `validate_scoped` report (engine,
/// backend, timings, rust-analyzer pid) is visible.
struct RawAdapter {
    child: Child,
    stdin: Option<ChildStdin>,
    stdout: BufReader<ChildStdout>,
    next_id: u64,
}

impl RawAdapter {
    fn spawn(scratch: &Path, envs: &[(&str, &str)]) -> Self {
        let mut cmd = sace_host::command(adapter_bin());
        cmd.stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .env("SACE_RS_SCRATCH_DIR", scratch)
            .env("SACE_RS_TARGET_DIR", check_target_dir())
            // Generous so a cold daemon really answers instead of silently escalating.
            .env("SACE_RS_RA_INIT_TIMEOUT_MS", "240000")
            .env("SACE_RS_RA_TIMEOUT_MS", "60000");
        for (k, v) in envs {
            cmd.env(k, v);
        }
        let mut child = cmd.spawn().expect("spawn adapter");
        let stdin = child.stdin.take();
        let stdout = BufReader::new(child.stdout.take().unwrap());
        Self {
            child,
            stdin,
            stdout,
            next_id: 1,
        }
    }

    fn pid(&self) -> u32 {
        self.child.id()
    }

    fn call(&mut self, method: &str, params: &Value) -> Value {
        let id = self.next_id;
        self.next_id += 1;
        let stdin = self.stdin.as_mut().unwrap();
        writeln!(
            stdin,
            "{}",
            json!({ "id": id, "method": method, "params": params })
        )
        .unwrap();
        stdin.flush().unwrap();
        let mut line = String::new();
        self.stdout.read_line(&mut line).unwrap();
        let resp: Value = serde_json::from_str(&line).unwrap();
        assert_eq!(resp["ok"], json!(true), "`{method}` failed: {resp}");
        resp["result"].clone()
    }

    fn import(&mut self, root: &Path) -> Snapshot {
        serde_json::from_value(self.call("import_repo", &json!({ "repo_root": root }))).unwrap()
    }

    fn validate(&mut self, snap: &Snapshot, to_check: &str) -> Value {
        self.call(
            "validate_scoped",
            &json!({ "snapshot": snap, "to_check": [to_check] }),
        )
    }

    /// Close stdin (clean EOF: the adapter's `Drop` runs) and reap it.
    fn close(mut self) {
        drop(self.stdin.take());
        let _ = self.child.wait();
    }

    /// SIGKILL (what `StdioAdapter`'s `Drop` does): no destructor runs in the adapter.
    fn kill(mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

impl Drop for RawAdapter {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

fn with_body(snap: &Snapshot, sid: &str, body: &str) -> Snapshot {
    let mut s = snap.clone();
    let sv = s.symbols.get_mut(sid).unwrap();
    sv.body = body.to_string();
    sv.rehash();
    s
}

type Diag = (String, u64, String, Option<String>);

/// Expected error: (code, line), or `None` for a clean verdict.
type Expect<'a> = Option<(&'a str, u64)>;

fn diags_of(report: &Value) -> Vec<Diag> {
    report["diagnostics"]
        .as_array()
        .unwrap()
        .iter()
        .map(|d| {
            (
                d["symbol_id"].as_str().unwrap().to_string(),
                d["line"].as_u64().unwrap(),
                d["message"].as_str().unwrap().to_string(),
                d["suggestion"].as_str().map(String::from),
            )
        })
        .collect()
}

fn backend(report: &Value) -> &str {
    report["backend"].as_str().unwrap()
}

/// Assert the report has an error with `code` on exactly `sid:line`.
fn assert_hit(report: &Value, sid: &str, line: u64, code: &str) {
    let ds = diags_of(report);
    assert!(
        ds.iter()
            .any(|(s, l, m, _)| s == sid && *l == line && m.contains(code)),
        "expected {code} at {sid}:{line}, got {ds:?} ({report})"
    );
}

/// Alive and not a zombie.
fn pid_alive(pid: u64) -> bool {
    sace_host::command("ps")
        .args(["-o", "stat=", "-p", &pid.to_string()])
        .output()
        .is_ok_and(|o| {
            let stat = String::from_utf8_lossy(&o.stdout).trim().to_string();
            !stat.is_empty() && !stat.starts_with('Z')
        })
}

fn wait_dead(pid: u64) -> bool {
    for _ in 0..200 {
        if !pid_alive(pid) {
            return true;
        }
        std::thread::sleep(std::time::Duration::from_millis(50));
    }
    false
}

fn rss_kib(pid: u64) -> u64 {
    sace_host::command("ps")
        .args(["-o", "rss=", "-p", &pid.to_string()])
        .output()
        .ok()
        .and_then(|o| String::from_utf8_lossy(&o.stdout).trim().parse().ok())
        .unwrap_or(0)
}

// Fixture edits that keep every signature (contracts stay valid) but change verdicts.
const TAX_CLEAN_EDIT: &str = "// Rounds half-up to the nearest cent.\npub fn calculate_tax(amount: i64, rate: f64) -> Money {\n    let raw = amount as f64 * rate;\n    Money::from_cents(raw.round() as i64)\n}";

/// `E0308` on line 3: `from_cents` takes `i64`, gets `f64`.
const TAX_E0308: &str = "// Rounds half-up to the nearest cent.\npub fn calculate_tax(amount: i64, rate: f64) -> Money {\n    Money::from_cents((amount as f64 * rate).round())\n}";

/// `E0425` on line 3: a bare unresolved name (rust-analyzer reports these; it does not report
/// unresolved *paths* like `tax::calcualte_tax`).
const TAX_E0425: &str = "// Rounds half-up to the nearest cent.\npub fn calculate_tax(amount: i64, rate: f64) -> Money {\n    Money::from_cents((amount as f64 * rate * surcharge).round() as i64)\n}";

/// Borrow checker `E0382` on line 4 (use after move) — invisible to rust-analyzer.
const DISC_E0382: &str = "pub fn apply_discount(price: Money, pct: f64) -> Money {\n    let label = String::from(\"discount\");\n    let moved = label;\n    let _len = label.len();\n    drop(moved);\n    Money::from_cents((price.cents as f64 * (1.0 - pct)).round() as i64)\n}";

/// Arity error on line 4 (rustc `E0061`; rust-analyzer files it as `E0107`).
const CHECKOUT_ARITY: &str = "/// Total for a subtotal in cents, after a 10% discount and tax (€ ✓).\npub fn checkout_total(subtotal: i64) -> Money {\n    let base = cents!(subtotal);\n    let discounted = tax::apply_discount(base);\n    let tax_due = tax::calculate_tax(discounted.cents, tax::DEFAULT_RATE);\n    discounted.add(tax_due)\n}";

/// The same edits through a `cargo` adapter and a direct-`rustc` adapter, compared exactly.
struct Differential {
    cargo: RawAdapter,
    rustc: RawAdapter,
    step: usize,
}

impl Differential {
    fn import(&mut self, root: &Path) -> Snapshot {
        let snap = self.cargo.import(root);
        assert_eq!(self.rustc.import(root).snapshot_id, snap.snapshot_id);
        snap
    }

    /// Validate with both engines; asserts identical diagnostics and the expected direct backend.
    /// `want` only constrains `sid` (the lib+bin case checks its bin error separately).
    fn check(
        &mut self,
        label: &str,
        s: &Snapshot,
        sid: &str,
        want: Expect<'_>,
        want_backend: &str,
    ) -> Value {
        self.step += 1;
        let c = self.cargo.validate(s, sid);
        let r = self.rustc.validate(s, sid);
        assert_eq!(c["engine"], "cargo");
        assert_eq!(r["engine"], "rustc");
        assert_eq!(backend(&c), "cargo");
        if let Some(note) = r["note"].as_str() {
            eprintln!("[rs-engines]          {label}: {note}");
        }
        assert_eq!(backend(&r), want_backend, "{label}: {r}");
        assert_eq!(r["soundness"], "StaticSound");
        // Exact parity: same verdict, same symbol_id:line, same rustc message and suggestion.
        assert_eq!(diags_of(&c), diags_of(&r), "{label}: cargo vs direct rustc");
        match want {
            None => assert!(
                diags_of(&r).iter().all(|d| d.0 != sid),
                "{label}: no error on {sid}: {r}"
            ),
            Some((code, line)) => assert_hit(&r, sid, line, code),
        }
        eprintln!(
            "[rs-engines] step {:>2} {label:<28} cargo {:>4} ms | {:<13} {:>4} ms | {} diag(s)",
            self.step,
            c["backend_ms"],
            backend(&r),
            r["backend_ms"],
            diags_of(&r).len()
        );
        r
    }
}

#[test]
fn rust_direct_rustc_matches_cargo_check_including_borrowck_and_manifest_invalidation() {
    let _guard = engine_test_guard();
    let tmp = unique_tmp("direct");
    let repo = tmp.join("repo");
    write_fixture_crate(&repo);
    let mut d = Differential {
        cargo: RawAdapter::spawn(&tmp.join("scratch-cargo"), &[("SACE_RS_ENGINE", "cargo")]),
        rustc: RawAdapter::spawn(&tmp.join("scratch-rustc"), &[("SACE_RS_ENGINE", "rustc")]),
        step: 0,
    };
    let snap = d.import(&repo);
    let tax = find_sym(&snap, "calculate_tax").symbol_id.clone();
    let disc = find_sym(&snap, "apply_discount").symbol_id.clone();
    let checkout = find_sym(&snap, "checkout_total").symbol_id.clone();
    let typo = CHECKOUT_FIXED.replace(
        "tax::calculate_tax(discounted,",
        "tax::calcualte_tax(discounted.cents,",
    );

    // (label, edited symbol, body, expected error code at line, or None = clean)
    let cases: Vec<(&str, &str, String, Expect<'_>)> = vec![
        ("clean edit", &tax, TAX_CLEAN_EDIT.into(), None),
        (
            "E0308 type error",
            &tax,
            TAX_E0308.into(),
            Some(("E0308", 3)),
        ),
        (
            "E0061 arity",
            &checkout,
            CHECKOUT_ARITY.into(),
            Some(("E0061", 4)),
        ),
        ("E0425 unresolved", &checkout, typo, Some(("E0425", 5))),
        (
            "E0382 borrowck",
            &disc,
            DISC_E0382.into(),
            Some(("E0382", 4)),
        ),
        ("revert", &tax, snap.symbols[&tax].body.clone(), None),
    ];
    for (i, (label, sid, body, want)) in cases.iter().enumerate() {
        let s = with_body(&snap, sid, body);
        let expect = if i == 0 {
            "cargo-capture"
        } else {
            "rustc-direct"
        };
        d.check(label, &s, sid, *want, expect);
    }

    // Manifest edit → fingerprint drift → clean re-capture, then direct again.
    fs::write(
        repo.join("Cargo.toml"),
        format!("{CARGO_TOML}\n[features]\nsace_probe = []\n"),
    )
    .unwrap();
    let clean = with_body(&snap, &tax, TAX_CLEAN_EDIT);
    d.check(
        "Cargo.toml [features] edit",
        &clean,
        &tax,
        None,
        "cargo-capture",
    );
    d.check(
        "after re-capture",
        &with_body(&snap, &disc, DISC_E0382),
        &disc,
        Some(("E0382", 4)),
        "rustc-direct",
    );

    // A brand-new path dependency: new `--extern`, re-captured, and usable from direct rustc.
    let helper = tmp.join("helper");
    fs::create_dir_all(helper.join("src")).unwrap();
    fs::write(
        helper.join("Cargo.toml"),
        "[package]\nname = \"sace_helper\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    fs::write(
        helper.join("src/lib.rs"),
        "pub fn bonus_cents() -> i64 {\n    5\n}\n",
    )
    .unwrap();
    fs::write(
        repo.join("Cargo.toml"),
        format!(
            "{CARGO_TOML}sace_helper = {{ path = {} }}\n",
            serde_json::to_string(helper.to_str().unwrap()).unwrap()
        ),
    )
    .unwrap();
    let uses_helper = CHECKOUT_FIXED
        .replace(
            "tax::calculate_tax(discounted,",
            "tax::calculate_tax(discounted.cents,",
        )
        .replace(
            "discounted.add(tax_due)",
            "discounted.add(tax_due).add(Money::from_cents(sace_helper::bonus_cents()))",
        );
    let helper_ok = with_body(&snap, &checkout, &uses_helper);
    d.check(
        "new path dependency",
        &helper_ok,
        &checkout,
        None,
        "cargo-capture",
    );
    let helper_bad = with_body(
        &snap,
        &checkout,
        &uses_helper.replace("bonus_cents()", "bonus_cents(1)"),
    );
    d.check(
        "bad call into new dep",
        &helper_bad,
        &checkout,
        Some(("E0061", 6)),
        "rustc-direct",
    );

    // A deleted dependency `.rmeta` is fingerprint drift too (never a stale E0463). The adapter
    // keeps one target dir per original manifest under `SACE_RS_TARGET_DIR`.
    let mut deleted = 0;
    for per_manifest in fs::read_dir(check_target_dir()).unwrap().flatten() {
        let Ok(deps) = fs::read_dir(per_manifest.path().join("debug/deps")) else {
            continue;
        };
        for ent in deps.flatten() {
            let name = ent.file_name().to_string_lossy().to_string();
            if name.starts_with("libsace_helper-")
                && Path::new(&name)
                    .extension()
                    .is_some_and(|e| e.eq_ignore_ascii_case("rmeta"))
            {
                fs::remove_file(ent.path()).unwrap();
                deleted += 1;
            }
        }
    }
    assert!(
        deleted > 0,
        "helper .rmeta present under {}",
        check_target_dir().display()
    );
    d.check(
        "dependency .rmeta deleted",
        &helper_ok,
        &checkout,
        None,
        "cargo-capture",
    );
    d.check(
        "warm again",
        &helper_bad,
        &checkout,
        Some(("E0061", 6)),
        "rustc-direct",
    );

    // Multi-unit replay: lib + bin of one package. The bin's `--extern` to the lib is redirected
    // to the lib's fresh replay output, so a lib signature change breaks the bin under direct
    // rustc exactly as under cargo.
    let app = tmp.join("app");
    fs::create_dir_all(app.join("src")).unwrap();
    fs::write(
        app.join("Cargo.toml"),
        "[package]\nname = \"sace_app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    fs::write(
        app.join("src/lib.rs"),
        "pub fn greet(n: u32) -> u32 {\n    n + 1\n}\n",
    )
    .unwrap();
    fs::write(
        app.join("src/main.rs"),
        "fn main() {\n    println!(\"{}\", sace_app::greet(1));\n}\n",
    )
    .unwrap();
    let app_snap = d.import(&app);
    let greet = find_sym(&app_snap, "greet").symbol_id.clone();
    let main_fn = find_sym(&app_snap, "main").symbol_id.clone();
    let r = d.check("lib+bin capture", &app_snap, &greet, None, "cargo-capture");
    assert!(
        r["note"].as_str().unwrap().contains("cached 2 unit(s)"),
        "lib and bin both captured: {r}"
    );
    let two_args = "pub fn greet(n: u32, m: u32) -> u32 {\n    n + m\n}";
    let mut widened = with_body(&app_snap, &greet, two_args);
    let contract: Contract = serde_json::from_value(
        d.rustc
            .call("extract_contract", &json!({ "body": two_args }))["contract"]
            .clone(),
    )
    .unwrap();
    widened.symbols.get_mut(&greet).unwrap().contract = contract;
    d.check(
        "lib signature breaks bin",
        &widened,
        &greet,
        None,
        "rustc-direct",
    );
    let r = d.rustc.validate(&widened, &greet);
    assert_hit(&r, &main_fn, 2, "E0061");
    d.check(
        "lib body error (bin skipped)",
        &with_body(
            &app_snap,
            &greet,
            "pub fn greet(n: u32) -> u32 {\n    n + \"1\"\n}",
        ),
        &greet,
        Some(("E0277", 2)),
        "rustc-direct",
    );
    d.check("lib+bin revert", &app_snap, &greet, None, "rustc-direct");

    // Regression: two mirrors of ONE package share a target dir. Cargo's unit hash is
    // workspace-relative, so mirror B's broken-but-older source must never be reported fresh
    // because mirror A just built a clean version of the same unit.
    let mut other = RawAdapter::spawn(&tmp.join("scratch-other"), &[("SACE_RS_ENGINE", "cargo")]);
    other.import(&app);
    let broken_app = with_body(
        &app_snap,
        &greet,
        "pub fn greet(n: u32) -> u32 {\n    n + \"1\"\n}",
    );
    assert_hit(&other.validate(&broken_app, &greet), &greet, 2, "E0277");
    let rebuilt = with_body(
        &app_snap,
        &greet,
        "pub fn greet(n: u32) -> u32 {\n    n + 2\n}",
    );
    assert!(diags_of(&d.cargo.validate(&rebuilt, &greet)).is_empty());
    let again = other.validate(&broken_app, &greet);
    assert_hit(&again, &greet, 2, "E0277");
    other.close();

    d.cargo.close();
    d.rustc.close();
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn rust_warm_ra_daemon_no_stale_diagnostics_crash_fallback_and_memory_bounds() {
    let _guard = engine_test_guard();
    let tmp = unique_tmp("ra");
    let repo = tmp.join("repo");
    write_fixture_crate(&repo);
    let scratch = tmp.join("scratch");
    let mut ra = RawAdapter::spawn(&scratch, &[("SACE_RS_ENGINE", "ra")]);
    let snap = ra.import(&repo);
    let tax = find_sym(&snap, "calculate_tax").symbol_id.clone();
    let disc = find_sym(&snap, "apply_discount").symbol_id.clone();
    let checkout = find_sym(&snap, "checkout_total").symbol_id.clone();
    let mut ra_pids: BTreeSet<u64> = BTreeSet::new();

    // Rapid clean → break → fix → break → fix, across two files: every step answered by the warm
    // daemon, with exactly the current step's diagnostics (no stale leftovers).
    let steps: Vec<(&str, Snapshot, &str, Expect<'_>)> = vec![
        ("clean", snap.clone(), tax.as_str(), None),
        (
            "break E0308",
            with_body(&snap, &tax, TAX_E0308),
            tax.as_str(),
            Some(("E0308", 3)),
        ),
        (
            "fix",
            with_body(&snap, &tax, TAX_CLEAN_EDIT),
            tax.as_str(),
            None,
        ),
        (
            "break E0425",
            with_body(&snap, &tax, TAX_E0425),
            tax.as_str(),
            Some(("E0425", 3)),
        ),
        ("fix (revert to disk)", snap.clone(), tax.as_str(), None),
        (
            "break arity in lib.rs",
            with_body(&snap, &checkout, CHECKOUT_ARITY),
            checkout.as_str(),
            Some(("E0107", 4)),
        ),
        ("fix lib.rs", snap.clone(), checkout.as_str(), None),
        (
            "break E0308 again",
            with_body(&snap, &tax, TAX_E0308),
            tax.as_str(),
            Some(("E0308", 3)),
        ),
        ("final fix", snap.clone(), tax.as_str(), None),
    ];
    let mut pid = 0;
    for (label, s, sid, want) in &steps {
        let r = ra.validate(s, sid);
        assert_eq!(r["engine"], "ra");
        assert_eq!(
            backend(&r),
            "ra",
            "{label}: answered by the warm daemon: {r}"
        );
        assert_eq!(r["soundness"], "TypecheckOnly", "{label}");
        assert_eq!(r["escalated"], json!(false), "{label}");
        let ds = diags_of(&r);
        match want {
            None => assert!(ds.is_empty(), "{label}: stale diagnostics leaked: {ds:?}"),
            Some((code, line)) => {
                assert_hit(&r, sid, *line, code);
                assert!(
                    ds.iter()
                        .all(|(dsid, _, m, _)| dsid == sid && m.contains(code)),
                    "{label}: only the current edit's errors: {ds:?}"
                );
            }
        }
        let this_pid = r["ra_pid"].as_u64().unwrap();
        assert!(pid == 0 || pid == this_pid, "{label}: same warm daemon");
        pid = this_pid;
        ra_pids.insert(pid);
        assert!(r["ra_open_docs"].as_u64().unwrap() <= 64);
        eprintln!(
            "[rs-engines] ra {label:<24} {:>5} ms, {} diag(s), {} open doc(s), RSS {} KiB",
            r["backend_ms"],
            ds.len(),
            r["ra_open_docs"],
            r["ra_rss_kib"]
        );
    }

    // rust-analyzer has no borrowck for moves: `ra` alone is only `TypecheckOnly`...
    let borrow = with_body(&snap, &disc, DISC_E0382);
    let r = ra.validate(&borrow, &disc);
    assert_eq!(r["soundness"], "TypecheckOnly");
    eprintln!(
        "[rs-engines] ra alone on E0382: {} diag(s) (TypecheckOnly: borrowck is not RA's job)",
        diags_of(&r).len()
    );

    // ...while `hybrid` certifies every RA-clean edit with direct rustc.
    let mut hy = RawAdapter::spawn(&tmp.join("scratch-hybrid"), &[("SACE_RS_ENGINE", "hybrid")]);
    hy.import(&repo);
    let r = hy.validate(&snap, &tax);
    assert_eq!(r["engine"], "hybrid");
    assert!(backend(&r).starts_with("ra+"), "{r}");
    assert!(diags_of(&r).is_empty(), "{r}");
    let r = hy.validate(&borrow, &disc);
    assert!(
        backend(&r).starts_with("ra+"),
        "RA clean → rustc certifies: {r}"
    );
    assert_eq!(r["soundness"], "StaticSound");
    assert_hit(&r, &disc, 4, "E0382");
    let r = hy.validate(&with_body(&snap, &tax, TAX_E0308), &tax);
    assert_eq!(backend(&r), "ra", "fast reject without rustc: {r}");
    assert_hit(&r, &tax, 3, "E0308");
    assert!(r["rustc_ms"].is_null(), "{r}");
    let r = hy.validate(&with_body(&snap, &tax, TAX_CLEAN_EDIT), &tax);
    assert_eq!(backend(&r), "ra+rustc-direct", "{r}");
    assert!(diags_of(&r).is_empty(), "{r}");
    ra_pids.insert(r["ra_pid"].as_u64().unwrap());

    // Crash: SIGKILL the daemon. The next call fails closed onto direct rustc (never approves the
    // broken edit), the dead child is reaped, and the call after that runs on a fresh daemon.
    assert!(
        sace_host::command("kill")
            .args(["-9", &pid.to_string()])
            .status()
            .unwrap()
            .success()
    );
    let r = ra.validate(&with_body(&snap, &tax, TAX_E0308), &tax);
    assert_eq!(r["escalated"], json!(true), "{r}");
    assert!(r["ra_fault"].as_str().unwrap().starts_with("fault"), "{r}");
    assert!(
        matches!(backend(&r), "rustc-direct" | "cargo-capture"),
        "{r}"
    );
    assert_eq!(r["soundness"], "StaticSound");
    assert_hit(&r, &tax, 3, "E0308");
    assert!(wait_dead(pid), "killed daemon {pid} reaped");
    let r = ra.validate(&with_body(&snap, &tax, TAX_E0425), &tax);
    assert_eq!(backend(&r), "ra", "respawned daemon answers: {r}");
    assert_hit(&r, &tax, 3, "E0425");
    let new_pid = r["ra_pid"].as_u64().unwrap();
    assert_ne!(new_pid, pid);
    ra_pids.insert(new_pid);

    // Missing binary: every verdict comes from direct rustc.
    let mut missing = RawAdapter::spawn(
        &tmp.join("scratch-missing"),
        &[
            ("SACE_RS_ENGINE", "ra"),
            ("SACE_RUST_ANALYZER", "/nonexistent/rust-analyzer"),
        ],
    );
    missing.import(&repo);
    for (s, sid, want) in [
        (with_body(&snap, &tax, TAX_E0308), &tax, Some(("E0308", 3))),
        (borrow.clone(), &disc, Some(("E0382", 4))),
        (snap.clone(), &tax, None),
    ] {
        let r = missing.validate(&s, sid);
        assert_eq!(r["escalated"], json!(true), "{r}");
        assert!(
            r["ra_fault"].as_str().unwrap().contains("cannot spawn"),
            "{r}"
        );
        assert_eq!(r["soundness"], "StaticSound");
        match want {
            Some((code, line)) => assert_hit(&r, sid, line, code),
            None => assert!(diags_of(&r).is_empty(), "{r}"),
        }
    }

    // Budgets: a request cap and an RSS cap both recycle the daemon (graceful shutdown).
    for (var, val, reason) in [
        ("SACE_RS_RA_MAX_REQUESTS", "4", "request budget"),
        ("SACE_RS_RA_MAX_RSS_MIB", "1", "RSS budget"),
    ] {
        let mut b = RawAdapter::spawn(
            &tmp.join(format!("scratch-{var}")),
            &[("SACE_RS_ENGINE", "ra"), (var, val)],
        );
        b.import(&repo);
        let r1 = b.validate(&with_body(&snap, &tax, TAX_E0308), &tax);
        assert_eq!(backend(&r1), "ra", "{r1}");
        assert_hit(&r1, &tax, 3, "E0308");
        assert!(r1["note"].as_str().unwrap_or("").contains(reason), "{r1}");
        let p1 = r1["ra_pid"].as_u64().unwrap();
        assert!(wait_dead(p1), "recycled daemon {p1} exited");
        let r2 = b.validate(&snap, &tax);
        assert_eq!(backend(&r2), "ra", "{r2}");
        assert!(
            diags_of(&r2).is_empty(),
            "fresh daemon, no stale E0308: {r2}"
        );
        let p2 = r2["ra_pid"].as_u64().unwrap();
        assert_ne!(p1, p2, "{reason} recycles the daemon");
        ra_pids.extend([p1, p2]);
        b.close();
    }

    // Orphans: clean EOF (adapter Drop kills + reaps) and SIGKILL of the adapter (RA sees EOF on
    // its stdin and exits) both leave zero rust-analyzer processes behind.
    let adapter_pids = [ra.pid(), hy.pid()];
    ra.close();
    hy.kill();
    missing.close();
    for p in &ra_pids {
        assert!(wait_dead(*p), "rust-analyzer {p} outlived its adapter");
    }
    for p in adapter_pids {
        assert!(wait_dead(u64::from(p)), "adapter {p} exited");
    }
    eprintln!(
        "[rs-engines] {} rust-analyzer daemons spawned, all exited",
        ra_pids.len()
    );
    let _ = fs::remove_dir_all(&tmp);
}

fn stats(ms: &mut [u128]) -> (u128, u128) {
    ms.sort_unstable();
    let mean = ms.iter().sum::<u128>() / u128::try_from(ms.len().max(1)).unwrap();
    (ms[ms.len() / 2], mean)
}

/// Warm numbers for one engine on one crate (milliseconds / KiB).
struct BenchRow {
    clean_p50: u128,
    clean_mean: u128,
    clean_backend_p50: u128,
    clean_engine_p50: u128,
    reject_p50: u128,
    reject_backend_p50: u128,
    reject_engine_p50: u128,
    adapter_rss: u64,
    ra_rss: u64,
}

fn backend_ms(report: &Value) -> u128 {
    u128::from(report["backend_ms"].as_u64().unwrap())
}

/// Checker-only time: rust-analyzer round trip + rustc / cargo process time.
fn engine_ms(report: &Value) -> u128 {
    u128::from(report["ra_ms"].as_u64().unwrap_or(0) + report["rustc_ms"].as_u64().unwrap_or(0))
}

fn bench_engine(
    engine: &str,
    root: &Path,
    scratch: &Path,
    sym: &str,
    clean: &dyn Fn(usize) -> String,
    broken: &dyn Fn(usize) -> String,
) -> BenchRow {
    const N: usize = 8;
    let mut ad = RawAdapter::spawn(scratch, &[("SACE_RS_ENGINE", engine)]);
    let snap = ad.import(root);
    let sid = find_sym(&snap, sym).symbol_id.clone();
    // Warm-up: cargo builds, rustc captures, RA loads + primes.
    let w = ad.validate(&with_body(&snap, &sid, &clean(1000)), &sid);
    assert!(diags_of(&w).is_empty(), "{engine} warm-up: {w}");
    let want = match engine {
        "cargo" => "cargo",
        "rustc" => "rustc-direct",
        "ra" => "ra",
        _ => "ra+rustc-direct",
    };
    let (mut clean_ms, mut clean_be, mut clean_en) = (Vec::new(), Vec::new(), Vec::new());
    let (mut err_ms, mut err_be, mut err_en) = (Vec::new(), Vec::new(), Vec::new());
    let mut ra_pid = 0;
    for i in 0..N {
        let t = super::bench_timer();
        let r = ad.validate(&with_body(&snap, &sid, &clean(i)), &sid);
        clean_ms.push(t.elapsed().as_millis());
        clean_be.push(backend_ms(&r));
        clean_en.push(engine_ms(&r));
        assert_eq!(backend(&r), want, "{engine} warm clean edit {i}: {r}");
        assert!(diags_of(&r).is_empty(), "{engine}: {r}");
        ra_pid = r["ra_pid"].as_u64().unwrap_or(0);
        let t = super::bench_timer();
        let r = ad.validate(&with_body(&snap, &sid, &broken(i)), &sid);
        err_ms.push(t.elapsed().as_millis());
        err_be.push(backend_ms(&r));
        err_en.push(engine_ms(&r));
        assert!(!diags_of(&r).is_empty(), "{engine} must reject: {r}");
    }
    let adapter_rss = rss_kib(u64::from(ad.pid()));
    let ra_rss = if ra_pid == 0 { 0 } else { rss_kib(ra_pid) };
    ad.close();
    let (clean_p50, clean_mean) = stats(&mut clean_ms);
    BenchRow {
        clean_p50,
        clean_mean,
        clean_backend_p50: stats(&mut clean_be).0,
        clean_engine_p50: stats(&mut clean_en).0,
        reject_p50: stats(&mut err_ms).0,
        reject_backend_p50: stats(&mut err_be).0,
        reject_engine_p50: stats(&mut err_en).0,
        adapter_rss,
        ra_rss,
    }
}

#[test]
fn rust_validator_latency_and_rss_benchmark() {
    let _guard = engine_test_guard();
    let tmp = unique_tmp("bench");
    let repo = tmp.join("repo");
    write_fixture_crate(&repo);
    let fixture_clean: &dyn Fn(usize) -> String = &|i: usize| {
        format!(
            "// Rounds half-up to the nearest cent.\npub fn calculate_tax(amount: i64, rate: f64) -> Money {{\n    let raw = amount as f64 * rate; // bench {i}\n    Money::from_cents(raw.round() as i64)\n}}"
        )
    };
    let fixture_broken: &dyn Fn(usize) -> String = &|i: usize| {
        TAX_E0308.replace(
            "Money::from_cents(",
            &format!("/* {i} */ Money::from_cents("),
        )
    };
    let engine_src = workspace_root().join("crates/sace-engine/src");
    let orig = {
        let mut ad = RawAdapter::spawn(&tmp.join("scratch-probe"), &[]);
        let snap = ad.import(&engine_src);
        let body = find_sym(&snap, "apply_overlay").body.clone();
        ad.close();
        body
    };
    let needle = "let mut syms = base.symbols.clone();";
    assert!(orig.contains(needle));
    let engine_clean: &dyn Fn(usize) -> String =
        &|i: usize| orig.replace(needle, &format!("{needle} // bench {i}"));
    let engine_broken: &dyn Fn(usize) -> String = &|i: usize| {
        orig.replace(
            needle,
            &format!("let mut syms: u64 = base.symbols.clone(); // {i}"),
        )
    };

    eprintln!(
        "[rs-bench] warm validate_scoped, N=8 edits per cell. wall = JSON-RPC round trip; \
         adapter = time inside validate_scoped; checker = rust-analyzer + rustc/cargo only"
    );
    eprintln!(
        "[rs-bench] {:<11} {:<6} | {:>18} {:>8} {:>8} | {:>11} {:>8} {:>8} | {:>7} {:>7}",
        "crate",
        "engine",
        "clean wall p50/avg",
        "adapter",
        "checker",
        "reject wall",
        "adapter",
        "checker",
        "adapter",
        "RA"
    );
    for (name, root, sym, clean, broken) in [
        (
            "fixture",
            repo.as_path(),
            "calculate_tax",
            fixture_clean,
            fixture_broken,
        ),
        (
            "sace-engine",
            engine_src.as_path(),
            "apply_overlay",
            engine_clean,
            engine_broken,
        ),
    ] {
        let scratch = tmp.join(format!("scratch-{name}"));
        for engine in ["cargo", "rustc", "ra", "hybrid"] {
            let b = bench_engine(engine, root, &scratch, sym, clean, broken);
            eprintln!(
                "[rs-bench] {name:<11} {engine:<6} | {:>8} /{:>6} ms {:>5} ms {:>5} ms | {:>8} ms {:>5} ms {:>5} ms | {:>3} MiB {:>3} MiB",
                b.clean_p50,
                b.clean_mean,
                b.clean_backend_p50,
                b.clean_engine_p50,
                b.reject_p50,
                b.reject_backend_p50,
                b.reject_engine_p50,
                b.adapter_rss / 1024,
                b.ra_rss / 1024
            );
        }
    }
    let _ = fs::remove_dir_all(&tmp);
}

// ── Field-trial P0s (recnepspencer/worth): multi-workspace, +x, tracked target/, cfg(test),
//    parent death ──────────────────────────────────────────────────────────────────────────

fn write_file(root: &Path, rel: &str, text: &str) {
    let p = root.join(rel);
    fs::create_dir_all(p.parent().unwrap()).unwrap();
    fs::write(p, text).unwrap();
}

/// Every file below `dir`, relative and `/`-separated.
fn files_below(dir: &Path) -> Vec<String> {
    let mut out: Vec<String> = tree_digest(dir).into_keys().collect();
    out.sort();
    out
}

fn manifest_dirs(report: &Value) -> Vec<String> {
    report["manifest_dirs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap().to_string())
        .collect()
}

fn git_in(dir: &Path, args: &[&str]) -> bool {
    sace_host::command("git")
        .arg("-C")
        .arg(dir)
        .args(args)
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .is_ok_and(|s| s.success())
}

/// Repo root = a Cargo workspace; `tools/subcrate` = a NESTED standalone `[workspace]` (Worth's
/// `tools/agent-context`). Imported from the repo root, an edit to the nested crate must be
/// validated against ITS manifest, mirroring only `tools/subcrate`.
#[test]
fn rust_nested_standalone_workspace_validates_against_its_own_manifest() {
    let _guard = engine_test_guard();
    let tmp = unique_tmp("nested_ws");
    let repo = tmp.join("repo");
    write_file(
        &repo,
        "Cargo.toml",
        "[workspace]\nmembers = [\"crates/core\"]\nresolver = \"2\"\n",
    );
    write_file(
        &repo,
        "crates/core/Cargo.toml",
        "[package]\nname = \"nested_core\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    );
    write_file(
        &repo,
        "crates/core/src/lib.rs",
        "pub fn core_fn() -> u32 {\n    1\n}\n",
    );
    write_file(
        &repo,
        "tools/subcrate/Cargo.toml",
        "[package]\nname = \"subcrate\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[workspace]\n",
    );
    write_file(&repo, "tools/subcrate/src/lib.rs", "pub mod render;\n");
    write_file(
        &repo,
        "tools/subcrate/src/render.rs",
        "pub fn render(n: u32) -> u32 {\n    n + 1\n}\n",
    );
    // A large root-only file that must never be copied for a subcrate validation.
    write_file(&repo, "assets/huge.txt", &"x".repeat(1 << 20));
    let scratch = tmp.join("scratch");
    let mut a = RawAdapter::spawn(&scratch, &[]);
    let snap = a.import(&repo);
    let render = snap
        .live_symbols()
        .map(|(_, sv)| sv)
        .find(|sv| sv.display_name == "render" && sv.namespace == "value")
        .expect("fn render")
        .symbol_id
        .clone();
    let core = find_sym(&snap, "core_fn").symbol_id.clone();
    let sub_dir = repo.join("tools/subcrate").to_string_lossy().to_string();

    let r = a.validate(&snap, &render);
    assert!(diags_of(&r).is_empty(), "clean nested-crate edit: {r}");
    assert_eq!(manifest_dirs(&r), vec![sub_dir.clone()], "{r}");
    // Only the nested workspace was mirrored.
    let mirrored = files_below(&scratch);
    assert!(
        mirrored.iter().any(|f| f.ends_with("crate/src/render.rs")),
        "{mirrored:?}"
    );
    assert!(
        !mirrored
            .iter()
            .any(|f| f.contains("crates/core") || f.contains("huge.txt") || f.contains("tools/")),
        "root workspace files mirrored for a nested-crate edit: {mirrored:?}"
    );

    // A type error in the nested crate maps to symbol_id:line, not `__crate__`.
    let bad = with_body(
        &snap,
        &render,
        "pub fn render(n: u32) -> u32 {\n    \"one\"\n}",
    );
    let r = a.validate(&bad, &render);
    assert_hit(&r, &render, 2, "E0308");

    // A delete in the nested workspace (no live symbol of it in `to_check`) is still checked
    // against the nested manifest: removing `render` breaks nothing there, and the root
    // workspace is not touched.
    let mut deleted = snap.clone();
    deleted.symbols.get_mut(&render).unwrap().alive = false;
    let r = a.validate(&deleted, &render);
    assert_eq!(
        manifest_dirs(&r),
        vec![sub_dir.clone()],
        "delete grouped: {r}"
    );
    assert!(diags_of(&r).is_empty(), "{r}");

    // The root workspace member still validates against the root workspace.
    let r = a.validate(&snap, &core);
    assert!(diags_of(&r).is_empty(), "{r}");
    assert_eq!(
        manifest_dirs(&r),
        vec![repo.to_string_lossy().to_string()],
        "{r}"
    );

    // A cross-workspace check runs both groups and fails closed if either fails.
    let both: Value = a.call(
        "validate_scoped",
        &json!({ "snapshot": bad, "to_check": [core, render] }),
    );
    assert_eq!(manifest_dirs(&both).len(), 2, "{both}");
    assert_hit(&both, &render, 2, "E0308");
    a.close();
    let _ = fs::remove_dir_all(&tmp);
}

/// Worth's `.cargo/config.toml` points `linker` at a repo-local wrapper script. The mirror must
/// keep its `+x` bit, or every check that links (here: a build script) fails with "could not
/// exec the linker".
#[cfg(unix)]
#[test]
fn rust_mirror_keeps_repo_local_linker_executable() {
    use std::os::unix::fs::PermissionsExt;
    let _guard = engine_test_guard();
    let host = String::from_utf8(
        sace_host::command("rustc")
            .arg("-vV")
            .output()
            .expect("rustc -vV")
            .stdout,
    )
    .unwrap()
    .lines()
    .find_map(|l| l.strip_prefix("host: ").map(String::from))
    .expect("host triple");
    let tmp = unique_tmp("linker");
    let repo = tmp.join("repo");
    write_file(
        &repo,
        "Cargo.toml",
        "[package]\nname = \"linked\"\nversion = \"0.1.0\"\nedition = \"2021\"\nbuild = \"build.rs\"\n",
    );
    write_file(
        &repo,
        "build.rs",
        "fn main() {\n    println!(\"cargo:rerun-if-changed=build.rs\");\n}\n",
    );
    write_file(&repo, "src/lib.rs", "pub fn linked() -> u32 {\n    1\n}\n");
    write_file(
        &repo,
        ".cargo/config.toml",
        &format!("[target.{host}]\nlinker = \"scripts/linker.sh\"\n"),
    );
    write_file(&repo, "scripts/linker.sh", "#!/bin/sh\nexec cc \"$@\"\n");
    fs::set_permissions(
        repo.join("scripts/linker.sh"),
        fs::Permissions::from_mode(0o755),
    )
    .unwrap();
    let scratch = tmp.join("scratch");
    let mut a = RawAdapter::spawn(&scratch, &[("SACE_RS_ENGINE", "cargo")]);
    let snap = a.import(&repo);
    let sid = find_sym(&snap, "linked").symbol_id.clone();
    let r = a.validate(&snap, &sid);
    assert!(
        diags_of(&r).is_empty(),
        "validation through a repo-local linker wrapper: {r}"
    );
    let script = tree_digest(&scratch)
        .into_keys()
        .find(|f| f.ends_with("scripts/linker.sh"))
        .expect("linker script mirrored");
    let mode = fs::metadata(scratch.join(&script))
        .unwrap()
        .permissions()
        .mode();
    assert_eq!(
        mode & 0o111,
        0o111,
        "mirrored linker is executable: {mode:o}"
    );
    a.close();
    let _ = fs::remove_dir_all(&tmp);
}

/// `.gitignore` ignores `**/target/`, but a TRACKED source module lives in `src/target/`
/// (Worth's `src/input/envelope/target/native_basis.rs`). It must be imported and mirrored, while
/// real build output under `target/` stays out.
#[test]
fn rust_tracked_source_under_target_dir_is_imported_and_mirrored() {
    let _guard = engine_test_guard();
    let tmp = unique_tmp("tracked_target");
    let repo = tmp.join("repo");
    write_file(
        &repo,
        "Cargo.toml",
        "[package]\nname = \"tracked_target\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    );
    write_file(
        &repo,
        "src/lib.rs",
        "pub mod target;\n\npub fn top() -> u32 {\n    target::native_basis()\n}\n",
    );
    write_file(
        &repo,
        "src/target/mod.rs",
        "pub fn native_basis() -> u32 {\n    7\n}\n",
    );
    write_file(&repo, "target/debug/junk.rs", "this is not rust {\n");
    write_file(
        &repo,
        "target/CACHEDIR.TAG",
        "Signature: 8a477f597d28d172789f06886806bc55\n",
    );
    write_file(&repo, ".gitignore", "**/target/\n!src/target/mod.rs\n");
    if !git_in(&repo, &["init", "-q"]) {
        eprintln!("[rs-e2e] git unavailable: skipping tracked-target test");
        return;
    }
    assert!(git_in(&repo, &["add", "-A"]));
    assert!(git_in(&repo, &["add", "-f", "src/target/mod.rs"]));
    let mut a = RawAdapter::spawn(&tmp.join("scratch"), &[]);
    let snap = a.import(&repo);
    let paths: BTreeSet<&str> = snap
        .containers
        .values()
        .map(|c| c.path_meta.as_str())
        .collect();
    assert_eq!(
        paths,
        ["src/lib.rs", "src/target/mod.rs"].into_iter().collect(),
        "tracked src/target/mod.rs imported, target/debug skipped"
    );
    let basis = find_sym(&snap, "native_basis").symbol_id.clone();
    let top = find_sym(&snap, "top").symbol_id.clone();
    assert!(has_edge(&snap.symbols[&top], &basis, EdgeKind::Calls));
    let r = a.validate(&snap, &basis);
    assert!(diags_of(&r).is_empty(), "mirror includes src/target/: {r}");
    let bad = with_body(
        &snap,
        &basis,
        "pub fn native_basis() -> u32 {\n    \"seven\"\n}",
    );
    assert_hit(&a.validate(&bad, &basis), &basis, 2, "E0308");
    a.close();
    let _ = fs::remove_dir_all(&tmp);
}

const CFG_TEST_LIB: &str = "pub fn foo(x: u32) -> u32 {\n    x + 1\n}\n\npub fn uses_foo() -> u32 {\n    foo(1)\n}\n\n#[cfg(test)]\nmod tests {\n    use super::*;\n\n    #[test]\n    fn glob() {\n        assert_eq!(foo(1), 2);\n    }\n}\n\n#[cfg(test)]\nmod named {\n    use super::foo;\n\n    #[test]\n    fn direct() {\n        let _ = foo(2);\n    }\n}\n";

/// Inline `#[cfg(test)] mod tests { use super::*; }` / `{ use super::foo; }` get caller edges,
/// a test-only type error is rejected by default (no `SACE_RS_ALL_TARGETS`), cold and warm, by
/// cargo and direct rustc alike.
#[test]
fn rust_cfg_test_modules_are_resolved_and_type_checked_by_default() {
    let _guard = engine_test_guard();
    let tmp = unique_tmp("cfg_test");
    let repo = tmp.join("repo");
    write_file(
        &repo,
        "Cargo.toml",
        "[package]\nname = \"cfg_test_crate\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    );
    write_file(&repo, "src/lib.rs", CFG_TEST_LIB);
    let mut d = Differential {
        cargo: RawAdapter::spawn(&tmp.join("scratch-cargo"), &[("SACE_RS_ENGINE", "cargo")]),
        rustc: RawAdapter::spawn(&tmp.join("scratch-rustc"), &[("SACE_RS_ENGINE", "rustc")]),
        step: 0,
    };
    let snap = d.import(&repo);
    let foo = find_sym(&snap, "foo").symbol_id.clone();
    let tests = find_sym(&snap, "tests").symbol_id.clone();
    let named = find_sym(&snap, "named").symbol_id.clone();
    assert!(
        has_edge(&snap.symbols[&tests], &foo, EdgeKind::Calls),
        "use super::*"
    );
    assert!(
        has_edge(&snap.symbols[&named], &foo, EdgeKind::Calls),
        "use super::foo"
    );
    assert!(has_edge(&snap.symbols[&named], &foo, EdgeKind::References));

    let r = d.check("cfg(test) clean", &snap, &tests, None, "cargo-capture");
    assert_eq!(r["all_targets"], json!(true), "{r}");
    let broken_test = "#[cfg(test)]\nmod tests {\n    use super::*;\n\n    #[test]\n    fn glob() {\n        assert_eq!(foo(42u8), 2);\n    }\n}";
    assert_eq!(
        snap.symbols[&tests].body,
        broken_test.replace("foo(42u8)", "foo(1)"),
        "fixture body"
    );
    let bad = with_body(&snap, &tests, broken_test);
    // Line 7 of the `tests` symbol: `assert_eq!(foo(42u8), 2);`.
    d.check(
        "cfg(test) type error (warm)",
        &bad,
        &tests,
        Some(("E0308", 7)),
        "rustc-direct",
    );
    // Explicit opt-out still exists.
    let mut off = RawAdapter::spawn(&tmp.join("scratch-off"), &[("SACE_RS_ALL_TARGETS", "0")]);
    off.import(&repo);
    let r = off.validate(&bad, &tests);
    assert!(
        diags_of(&r).is_empty(),
        "SACE_RS_ALL_TARGETS=0 skips test targets: {r}"
    );
    assert_eq!(r["all_targets"], json!(false));
    off.close();
    // Non-test edits keep the cheaper lib-only check.
    let r = d.rustc.validate(&snap, &foo);
    assert_eq!(r["all_targets"], json!(false), "{r}");
    d.cargo.close();
    d.rustc.close();
    let _ = fs::remove_dir_all(&tmp);
}

/// Through the unchanged `McpServer`: `rename_symbol foo -> bar` rewrites the inline test modules
/// too, and a later signature change that leaves them stale is rejected at commit (edge ->
/// impacted -> `to_check` -> test targets checked).
#[test]
fn rust_rename_updates_cfg_test_modules_and_stale_tests_reject_commit() {
    let _guard = engine_test_guard();
    let tmp = unique_tmp("cfg_test_mcp");
    let repo = tmp.join("repo");
    write_file(
        &repo,
        "Cargo.toml",
        "[package]\nname = \"cfg_test_mcp\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    );
    write_file(&repo, "src/lib.rs", CFG_TEST_LIB);
    let adapter = spawn_rs_adapter(&tmp.join("scratch"));
    let snap = adapter.import_repo(repo.to_str().unwrap()).unwrap();
    let foo = find_sym(&snap, "foo").symbol_id.clone();
    let tests = find_sym(&snap, "tests").symbol_id.clone();
    let named = find_sym(&snap, "named").symbol_id.clone();
    let uses = find_sym(&snap, "uses_foo").symbol_id.clone();
    let mut store = SqliteStore::open(tmp.join("cfg.sace.db"), 8).unwrap();
    store.ensure_root(snap.clone(), "main").unwrap();
    let mut mcp = Mcp {
        server: McpServer::new(3, 64),
        store,
        adapter: &adapter,
    };
    let callers = mcp.ok("callers", json!({ "symbol_id": foo }));
    let caller_ids: BTreeSet<&str> = callers["callers"]
        .as_array()
        .unwrap()
        .iter()
        .map(|c| c["symbol_id"].as_str().unwrap())
        .collect();
    for want in [&tests, &named, &uses] {
        assert!(caller_ids.contains(want.as_str()), "{want} in {callers}");
    }

    let tx = mcp.ok("begin_tx", json!({}))["tx_id"].as_u64().unwrap();
    mcp.ok(
        "rename_symbol",
        json!({ "tx_id": tx, "symbol_id": foo, "new_name": "bar" }),
    );
    mcp.ok("commit", json!({ "tx_id": tx }));
    let body = |mcp: &mut Mcp<'_>, sid: &str| {
        mcp.ok("read_symbol", json!({ "symbol_id": sid }))["symbol"]["body"]
            .as_str()
            .unwrap()
            .to_string()
    };
    let named_body = body(&mut mcp, &named);
    assert!(named_body.contains("use super::bar;"), "{named_body}");
    assert!(named_body.contains("bar(2)"), "{named_body}");
    assert!(body(&mut mcp, &tests).contains("bar(1)"));
    assert!(!body(&mut mcp, &tests).contains("foo"));

    // Manual signature change that updates the lib caller but leaves the tests stale.
    let tx = mcp.ok("begin_tx", json!({}))["tx_id"].as_u64().unwrap();
    mcp.ok(
        "write_symbol",
        json!({ "tx_id": tx, "symbol_id": foo, "body": "pub fn bar(x: u32, y: u32) -> u32 {\n    x + y\n}" }),
    );
    mcp.ok(
        "write_symbol",
        json!({ "tx_id": tx, "symbol_id": uses, "body": "pub fn uses_foo() -> u32 {\n    bar(1, 1)\n}" }),
    );
    let (ok, rejected) = mcp.tool("commit", json!({ "tx_id": tx }));
    assert!(
        !ok,
        "stale #[cfg(test)] callers must reject the commit: {rejected}"
    );
    assert!(
        rejected.to_string().contains("E0061"),
        "rustc arity error from the test module: {rejected}"
    );
    let _ = fs::remove_dir_all(&tmp);
}

/// `sace-mcp` killed while the adapter is busy: the adapter (reparented, never seeing stdin EOF
/// because the pipe is still open) must exit within a second and take its children with it.
#[cfg(unix)]
#[test]
fn rust_adapter_exits_and_kills_children_when_parent_dies_mid_request() {
    use std::os::unix::fs::PermissionsExt;
    let tmp = unique_tmp("orphan");
    let repo = tmp.join("repo");
    write_fixture_crate(&repo);
    let pidfile = tmp.join("fake-cargo.pid");
    let fake_cargo = tmp.join("fake-cargo.sh");
    fs::write(
        &fake_cargo,
        "#!/bin/sh\necho $$ > \"$SACE_TEST_PIDFILE\"\nexec sleep 60\n",
    )
    .unwrap();
    fs::set_permissions(&fake_cargo, fs::Permissions::from_mode(0o755)).unwrap();

    // Parent = a shell that starts the adapter (stdin = our pipe, via fd 3) and then waits.
    let mut parent = sace_host::command("sh")
        .arg("-c")
        .arg("exec 3<&0; \"$0\" <&3 3<&- & echo $!; wait")
        .arg(adapter_bin())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .env("SACE_RS_SCRATCH_DIR", tmp.join("scratch"))
        .env("SACE_RS_TARGET_DIR", tmp.join("target"))
        .env("SACE_CARGO", &fake_cargo)
        .env("SACE_TEST_PIDFILE", &pidfile)
        .spawn()
        .unwrap();
    let mut out = BufReader::new(parent.stdout.take().unwrap());
    let mut line = String::new();
    out.read_line(&mut line).unwrap();
    let adapter_pid: u64 = line.trim().parse().unwrap();
    let mut stdin = parent.stdin.take().unwrap();
    let mut rpc = |id: u64, method: &str, params: Value| {
        writeln!(
            stdin,
            "{}",
            json!({ "id": id, "method": method, "params": params })
        )
        .unwrap();
        stdin.flush().unwrap();
    };
    rpc(1, "import_repo", json!({ "repo_root": repo }));
    line.clear();
    out.read_line(&mut line).unwrap();
    let resp: Value = serde_json::from_str(&line).unwrap();
    let snap: Snapshot = serde_json::from_value(resp["result"].clone()).unwrap();
    let sid = find_sym(&snap, "calculate_tax").symbol_id.clone();
    // A long request: validation blocks in the (fake) `cargo metadata`.
    rpc(
        2,
        "validate_scoped",
        json!({ "snapshot": snap, "to_check": [sid] }),
    );
    let mut cargo_pid = None;
    for _ in 0..200 {
        if let Some(p) = fs::read_to_string(&pidfile)
            .ok()
            .and_then(|s| s.trim().parse::<u64>().ok())
        {
            cargo_pid = Some(p);
            break;
        }
        std::thread::sleep(std::time::Duration::from_millis(25));
    }
    let cargo_pid = cargo_pid.expect("fake cargo started");
    assert!(pid_alive(adapter_pid) && pid_alive(cargo_pid));

    // Kill the parent; keep the adapter's stdin pipe OPEN (only the watchdog can save us).
    let t = super::bench_timer();
    parent.kill().unwrap();
    let _ = parent.wait();
    let mut gone = false;
    while t.elapsed().as_millis() < 1000 {
        if !pid_alive(adapter_pid) && !pid_alive(cargo_pid) {
            gone = true;
            break;
        }
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
    let ms = t.elapsed().as_millis();
    let (a_alive, c_alive) = (pid_alive(adapter_pid), pid_alive(cargo_pid));
    if !gone {
        let _ = sace_host::command("kill")
            .args(["-9", &adapter_pid.to_string(), &cargo_pid.to_string()])
            .status();
    }
    assert!(
        gone,
        "after parent death: adapter alive={a_alive}, cargo child alive={c_alive} after {ms} ms"
    );
    eprintln!("[rs-e2e] orphan watchdog: adapter + child gone {ms} ms after parent death");
    drop(stdin);
    let _ = fs::remove_dir_all(&tmp);
}

/// A signal to the whole process group (Ctrl-C on a foreground `sace-mcp`, a supervisor killing
/// the group) must still reach the adapter's `cargo` child: children are not moved out of the
/// adapter's group.
#[cfg(unix)]
#[test]
fn rust_adapter_children_share_its_process_group_for_group_signals() {
    use std::os::unix::fs::PermissionsExt;
    use std::os::unix::process::CommandExt;
    let tmp = unique_tmp("pgroup");
    let repo = tmp.join("repo");
    write_fixture_crate(&repo);
    let pidfile = tmp.join("fake-cargo.pid");
    let fake_cargo = tmp.join("fake-cargo.sh");
    fs::write(
        &fake_cargo,
        "#!/bin/sh\necho $$ > \"$SACE_TEST_PIDFILE\"\nexec sleep 60\n",
    )
    .unwrap();
    fs::set_permissions(&fake_cargo, fs::Permissions::from_mode(0o755)).unwrap();
    let mut child = sace_host::command(adapter_bin())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .env("SACE_RS_SCRATCH_DIR", tmp.join("scratch"))
        .env("SACE_RS_TARGET_DIR", tmp.join("target"))
        .env("SACE_CARGO", &fake_cargo)
        .env("SACE_TEST_PIDFILE", &pidfile)
        .process_group(0)
        .spawn()
        .unwrap();
    let adapter_pid = u64::from(child.id());
    let mut stdin = child.stdin.take().unwrap();
    let mut out = BufReader::new(child.stdout.take().unwrap());
    writeln!(
        stdin,
        "{}",
        json!({ "id": 1, "method": "import_repo", "params": { "repo_root": repo } })
    )
    .unwrap();
    stdin.flush().unwrap();
    let mut line = String::new();
    out.read_line(&mut line).unwrap();
    let resp: Value = serde_json::from_str(&line).unwrap();
    let snap: Snapshot = serde_json::from_value(resp["result"].clone()).unwrap();
    let sid = find_sym(&snap, "calculate_tax").symbol_id.clone();
    writeln!(
        stdin,
        "{}",
        json!({ "id": 2, "method": "validate_scoped", "params": { "snapshot": snap, "to_check": [sid] } })
    )
    .unwrap();
    stdin.flush().unwrap();
    let mut cargo_pid = None;
    for _ in 0..200 {
        if let Some(p) = fs::read_to_string(&pidfile)
            .ok()
            .and_then(|s| s.trim().parse::<u64>().ok())
        {
            cargo_pid = Some(p);
            break;
        }
        std::thread::sleep(std::time::Duration::from_millis(25));
    }
    let cargo_pid = cargo_pid.expect("fake cargo started");
    // SIGINT to the adapter's whole process group, as a terminal Ctrl-C would send it. The `--`
    // is required: Linux procps-ng `kill` misreads a negative PID right after a signal option
    // (`kill -INT -6640` signals group 6, not 6640), so without it the group is never signalled.
    assert!(
        sace_host::command("kill")
            .args(["-s", "INT", "--", &format!("-{adapter_pid}")])
            .status()
            .unwrap()
            .success()
    );
    let _ = child.wait();
    let mut gone = false;
    for _ in 0..50 {
        if !pid_alive(cargo_pid) {
            gone = true;
            break;
        }
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
    if !gone {
        let _ = sace_host::command("kill")
            .args(["-9", &cargo_pid.to_string()])
            .status();
    }
    assert!(
        gone,
        "cargo child survived a signal to the adapter's process group"
    );
    assert!(!pid_alive(adapter_pid));
    drop(stdin);
    let _ = fs::remove_dir_all(&tmp);
}

/// One-shot piping (`printf '…\n…\n' | sace-adapter-rs`): stdin hits EOF before the replies are
/// written, yet every queued request is answered in order and the process exits cleanly.
#[test]
fn rust_adapter_answers_queued_requests_after_clean_stdin_eof() {
    let tmp = unique_tmp("eof");
    let repo = tmp.join("repo");
    write_fixture_crate(&repo);
    let mut child = sace_host::command(adapter_bin())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .spawn()
        .unwrap();
    {
        let mut stdin = child.stdin.take().unwrap();
        for (id, method, params) in [
            (1, "import_repo", json!({ "repo_root": repo })),
            (
                2,
                "extract_contract",
                json!({ "body": "pub fn a(x: u8) -> u8 { x }" }),
            ),
            (3, "parse_symbol", json!({ "body": "pub struct S;" })),
        ] {
            writeln!(
                stdin,
                "{}",
                json!({ "id": id, "method": method, "params": params })
            )
            .unwrap();
        }
    } // stdin closed here, before any reply is read
    let out = child.wait_with_output().unwrap();
    assert!(
        out.status.success(),
        "clean exit after EOF: {:?}",
        out.status
    );
    let replies: Vec<Value> = String::from_utf8(out.stdout)
        .unwrap()
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(
        replies
            .iter()
            .map(|r| r["id"].as_u64().unwrap())
            .collect::<Vec<_>>(),
        vec![1, 2, 3]
    );
    assert!(
        replies.iter().all(|r| r["ok"] == json!(true)),
        "{replies:?}"
    );
    let _ = fs::remove_dir_all(&tmp);
}

// ── Multi-crate workspace: SACE `main` drifted from the on-disk checkout ────────────────────

/// `crates/lib_a` + `crates/app_b` (depends on `lib_a`), the on-disk checkout every fresh
/// adapter mirrors its unprojected files from.
fn write_two_crate_workspace(repo: &Path) {
    write_file(
        repo,
        "Cargo.toml",
        "[workspace]\nmembers = [\"crates/lib_a\", \"crates/app_b\"]\nresolver = \"2\"\n",
    );
    write_file(
        repo,
        "crates/lib_a/Cargo.toml",
        "[package]\nname = \"lib_a\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    );
    write_file(
        repo,
        "crates/lib_a/src/lib.rs",
        "pub mod old;\n\npub fn scale(x: u32) -> u32 {\n    x * 2\n}\n",
    );
    write_file(
        repo,
        "crates/lib_a/src/old.rs",
        "pub fn legacy() -> u32 {\n    crate::scale(3)\n}\n",
    );
    write_file(
        repo,
        "crates/app_b/Cargo.toml",
        "[package]\nname = \"app_b\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\nlib_a = { path = \"../lib_a\" }\n",
    );
    write_file(
        repo,
        "crates/app_b/src/lib.rs",
        "pub mod other;\n\npub fn unrelated() -> u32 {\n    1\n}\n\npub fn uses_other() -> u32 {\n    other::helper()\n}\n",
    );
    write_file(
        repo,
        "crates/app_b/src/other.rs",
        "pub fn helper() -> u32 {\n    7\n}\n",
    );
}

/// The 20-agent swarm bug (agents 09, 12, 13, 14, 17, 19): Agent A commits a brand-new module
/// `lib_a::extra` (plus a sibling caller in `app_b/src/other.rs`, a deleted `lib_a/src/old.rs`
/// and a changed `lib_a::scale` signature) to SACE `main` WITHOUT exporting it to disk. Agent B,
/// with a fresh `CommitEngine` and a fresh adapter process whose scratch mirror starts cold from
/// the stale on-disk checkout, edits `app_b`. Its closure slice alone would make cargo compile
/// the projected `other.rs` against the on-disk `lib_a` (no `extra`, old `scale`) and reject a
/// valid commit: every container where `main` differs from the disk checkout must be projected.
#[test]
fn rust_sibling_crate_changes_not_on_disk_are_projected_for_a_fresh_adapter() {
    let _guard = engine_test_guard();
    let tmp = unique_tmp("sibling_drift");
    let repo = tmp.join("repo");
    write_two_crate_workspace(&repo);
    let db = tmp.join("drift.sace.db");
    let disk_before = tree_digest(&repo);

    // ── Agent A: imports, commits `lib_a::extra` + its sibling caller, then a delete. ──
    let adapter_a = spawn_rs_adapter(&tmp.join("scratch_a"));
    let snap = adapter_a.import_repo(repo.to_str().unwrap()).unwrap();
    let lib_a_ctr = ctr_by_path(&snap, "crates/lib_a/src/lib.rs")
        .container_id
        .clone();
    let old_ctr = ctr_by_path(&snap, "crates/lib_a/src/old.rs")
        .container_id
        .clone();
    let helper = find_sym(&snap, "helper").symbol_id.clone();
    let scale = find_sym(&snap, "scale").symbol_id.clone();
    let old_mod = find_sym(&snap, "old").symbol_id.clone();
    let unrelated = find_sym(&snap, "unrelated").symbol_id.clone();
    let uses_other = find_sym(&snap, "uses_other").symbol_id.clone();
    {
        let mut store = SqliteStore::open(&db, 8).unwrap();
        store.ensure_root(snap.clone(), "main").unwrap();
        let mut a = Mcp {
            server: McpServer::new(3, 64),
            store,
            adapter: &adapter_a,
        };
        let tx = a.ok("begin_tx", json!({}))["tx_id"].as_u64().unwrap();
        let extra_ctr = a.ok(
            "create_container",
            json!({ "tx_id": tx, "path": "crates/lib_a/src/extra.rs" }),
        )["container_id"]
            .as_str()
            .unwrap()
            .to_string();
        a.ok(
            "create_symbol",
            json!({ "tx_id": tx, "container_id": extra_ctr, "body": "pub fn magic() -> u32 {\n    42\n}" }),
        );
        a.ok(
            "create_symbol",
            json!({ "tx_id": tx, "container_id": lib_a_ctr, "body": "pub mod extra;" }),
        );
        a.ok(
            "write_symbol",
            json!({ "tx_id": tx, "symbol_id": helper, "body": "pub fn helper() -> u32 {\n    lib_a::extra::magic()\n}" }),
        );
        a.ok(
            "commit",
            json!({ "tx_id": tx, "message": "A: lib_a::extra" }),
        );

        // A deletes `lib_a/src/old.rs` (still on disk) and widens `scale` to `u64`: the stale
        // on-disk `old.rs` calls `scale(3)` against the old `u32` signature.
        let tx = a.ok("begin_tx", json!({}))["tx_id"].as_u64().unwrap();
        a.ok(
            "delete_symbol",
            json!({ "tx_id": tx, "symbol_id": old_mod }),
        );
        a.ok(
            "delete_container",
            json!({ "tx_id": tx, "container_id": old_ctr, "cascade_symbols": true }),
        );
        a.ok(
            "write_symbol",
            json!({ "tx_id": tx, "symbol_id": scale, "body": "pub fn scale(x: u64) -> u64 {\n    x * 2\n}" }),
        );
        a.ok(
            "commit",
            json!({ "tx_id": tx, "message": "A: drop old.rs, widen scale" }),
        );
    }
    drop(adapter_a);
    assert_eq!(
        tree_digest(&repo),
        disk_before,
        "nothing was exported: the disk checkout is still the imported one"
    );

    // ── Agent B: fresh store handle, fresh engine, fresh adapter (cold scratch mirror). ──
    let root_s = repo.to_str().unwrap().to_string();
    let scratch_b = tmp.join("scratch_b").to_str().unwrap().to_string();
    let target_s = check_target_dir().to_str().unwrap().to_string();
    let adapter_b = StdioAdapter::spawn_with_env(
        "rust",
        SoundnessMode::StaticSound,
        adapter_bin().to_str().unwrap(),
        &[],
        &[
            ("SACE_RS_SCRATCH_DIR", &scratch_b),
            ("SACE_RS_TARGET_DIR", &target_s),
            ("SACE_REPO_ROOT", &root_s),
        ],
    )
    .expect("spawn fresh Rust adapter for agent B");
    let mut b = Mcp {
        server: McpServer::new(3, 64),
        store: SqliteStore::open(&db, 8).unwrap(),
        adapter: &adapter_b,
    };
    let clean = |r: &Value, what: &str| {
        assert_eq!(r["advisory_diagnostics"], json!([]), "{what}: {r:#}");
    };

    // A stale tx (begun before B's commits) exercises `rebase_tx` later.
    let stale_tx = b.ok("begin_tx", json!({}))["tx_id"].as_u64().unwrap();
    let w = b.ok(
        "write_symbol",
        json!({ "tx_id": stale_tx, "symbol_id": uses_other, "body": "pub fn uses_other() -> u32 {\n    other::helper() + 1\n}" }),
    );
    clean(&w, "stale tx write");

    // B1: an edit in `app_b/src/lib.rs` that never names `lib_a::extra`, while its sibling
    // `other.rs` (in SACE, not on disk) does.
    let tx = b.ok("begin_tx", json!({}))["tx_id"].as_u64().unwrap();
    let w = b.ok(
        "write_symbol",
        json!({ "tx_id": tx, "symbol_id": unrelated, "body": "pub fn unrelated() -> u32 {\n    2\n}" }),
    );
    clean(&w, "B1 write_symbol");
    let (ok, r) = b.tool("commit", json!({ "tx_id": tx, "message": "B1" }));
    assert!(
        ok,
        "B1 (unrelated edit beside a drifted sibling) must land: {r:#}"
    );

    // B2: a direct call into the new module and the widened signature.
    let tx = b.ok("begin_tx", json!({}))["tx_id"].as_u64().unwrap();
    let w = b.ok(
        "write_symbol",
        json!({ "tx_id": tx, "symbol_id": unrelated, "body": "pub fn unrelated() -> u32 {\n    lib_a::extra::magic() + lib_a::scale(5) as u32\n}" }),
    );
    clean(&w, "B2 write_symbol");
    let (ok, r) = b.tool("commit", json!({ "tx_id": tx, "message": "B2" }));
    assert!(
        ok,
        "B2 (direct call to lib_a::extra::magic) must land: {r:#}"
    );

    // `rebase_tx` + commit of the stale tx against the drifted HEAD.
    let r = b.ok("rebase_tx", json!({ "tx_id": stale_tx }));
    clean(&r, "rebase_tx");
    let (ok, r) = b.tool("commit", json!({ "tx_id": stale_tx, "message": "B stale" }));
    assert!(ok, "rebased stale tx must land: {r:#}");

    // B3: a real type error against the new module still fails closed, with rustc's code.
    let tx = b.ok("begin_tx", json!({}))["tx_id"].as_u64().unwrap();
    b.ok(
        "write_symbol",
        json!({ "tx_id": tx, "symbol_id": unrelated, "body": "pub fn unrelated() -> u32 {\n    let s: String = lib_a::extra::magic();\n    s.len() as u32\n}" }),
    );
    let (ok, r) = b.tool("commit", json!({ "tx_id": tx }));
    assert!(
        !ok,
        "a type error calling lib_a::extra::magic must reject: {r:#}"
    );
    let text = r.to_string();
    assert!(
        text.contains("E0308"),
        "rustc mismatched-types error: {r:#}"
    );
    assert!(
        !text.contains("could not find") && !text.contains("unresolved"),
        "the rejection is the real type error, not a stale-mirror resolution error: {r:#}"
    );
    b.ok("abort", json!({ "tx_id": tx }));

    // B4: the deleted `old.rs` (still on disk, calling the old `scale(u32)`) never breaks B.
    let tx = b.ok("begin_tx", json!({}))["tx_id"].as_u64().unwrap();
    let w = b.ok(
        "write_symbol",
        json!({ "tx_id": tx, "symbol_id": uses_other, "body": "pub fn uses_other() -> u32 {\n    other::helper() + lib_a::scale(1) as u32\n}" }),
    );
    clean(&w, "B4 write_symbol");
    let (ok, r) = b.tool("commit", json!({ "tx_id": tx, "message": "B4" }));
    assert!(ok, "B4 beside a deleted-in-SACE file must land: {r:#}");

    assert_eq!(
        tree_digest(&repo),
        disk_before,
        "B never touched the disk checkout"
    );
    drop(b);
    drop(adapter_b);
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn rust_sibling_crate_drift_survives_git_sync_standalone_snapshot() {
    use sace_engine::ObjectStore as _;
    let _guard = engine_test_guard();
    let tmp = unique_tmp("sibling_drift_after_git_sync");
    let repo = tmp.join("repo");
    write_two_crate_workspace(&repo);
    let db = tmp.join("drift_sync.sace.db");

    let adapter = spawn_rs_adapter(&tmp.join("scratch"));
    let snap = adapter.import_repo(repo.to_str().unwrap()).unwrap();
    let lib_a_ctr = ctr_by_path(&snap, "crates/lib_a/src/lib.rs")
        .container_id
        .clone();
    let unrelated = find_sym(&snap, "unrelated").symbol_id.clone();

    let mut store = SqliteStore::open(&db, 8).unwrap();
    let root_cid = store.ensure_root(snap.clone(), "main").unwrap();
    // Simulate a `sync_from_git` commit storing a standalone snapshot matching disk.
    let mut synced = snap;
    synced.snapshot_id = format!("sync-{}", synced.snapshot_id);
    let sync_snap_id = store.put_snapshot(synced).unwrap();
    let sync_commit = sace_model::Commit {
        commit_id: "commit_git_sync_1".into(),
        parents: vec![root_cid.clone()],
        snapshot_id: sync_snap_id,
        seq: 1,
        written_symbols: BTreeSet::new(),
        agent_id: "git-sync:deadbeef1234".into(),
        message: None,
        timestamp_ms: None,
    };
    let sync_cid = store.put_commit(sync_commit).unwrap();
    store.cas_ref("main", Some(&root_cid), sync_cid).unwrap();

    let mut mcp = Mcp {
        server: McpServer::new(3, 64),
        store,
        adapter: &adapter,
    };
    // Commit 1 after git-sync: create a new module `lib_a::extra` in SACE only (never exported).
    let tx1 = mcp.ok("begin_tx", json!({}))["tx_id"].as_u64().unwrap();
    let extra_ctr = mcp.ok(
        "create_container",
        json!({ "tx_id": tx1, "path": "crates/lib_a/src/extra.rs" }),
    )["container_id"]
        .as_str()
        .unwrap()
        .to_string();
    mcp.ok(
        "create_symbol",
        json!({ "tx_id": tx1, "container_id": extra_ctr, "body": "pub fn magic() -> u32 {\n    77\n}" }),
    );
    mcp.ok(
        "create_symbol",
        json!({ "tx_id": tx1, "container_id": lib_a_ctr, "body": "pub mod extra;" }),
    );
    let (ok1, r1) = mcp.tool("commit", json!({ "tx_id": tx1, "message": "add extra" }));
    assert!(ok1, "commit 1 after git-sync must land: {r1:#}");

    // Commit 2: edit ONLY sibling crate `app_b` calling `lib_a::extra::magic()` without touching
    // `lib_a` at all. Must validate cleanly via `disk_drift_seeds` stopping at `git-sync:*`.
    let tx2 = mcp.ok("begin_tx", json!({}))["tx_id"].as_u64().unwrap();
    mcp.ok(
        "write_symbol",
        json!({
            "tx_id": tx2,
            "symbol_id": unrelated,
            "body": "pub fn unrelated() -> u32 {\n    lib_a::extra::magic()\n}"
        }),
    );
    let (ok2, r2) = mcp.tool("commit", json!({ "tx_id": tx2, "message": "call extra" }));
    assert!(
        ok2,
        "sibling crate commit after git-sync must see SACE-only lib_a::extra: {r2:#}"
    );

    drop(mcp);
    drop(adapter);
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn rust_workspace_callers_and_impacted_tests_follow_crate_edges() {
    let _guard = engine_test_guard();
    let tmp = unique_tmp("workspace_impact");
    let repo = tmp.join("repo");
    write_two_crate_workspace(&repo);
    write_file(
        &repo,
        "crates/app_b/src/lib.rs",
        "pub fn workspace_total() -> u32 { 7 }\n",
    );
    write_file(
        &repo,
        "crates/app_b/tests/workspace.rs",
        "#[test]\nfn checks_total() { app_b::workspace_total(); }\n",
    );

    let adapter = spawn_rs_adapter(&tmp.join("scratch"));
    let snapshot = adapter.import_repo(repo.to_str().unwrap()).unwrap();
    let scale = find_sym(&snapshot, "scale").symbol_id.clone();
    let total = find_sym(&snapshot, "workspace_total").symbol_id.clone();
    let test = find_sym(&snapshot, "checks_total").symbol_id.clone();
    let mut store = SqliteStore::open(tmp.join("impact.sace.db"), 8).unwrap();
    store.ensure_root(snapshot, "main").unwrap();
    let mut mcp = Mcp {
        server: McpServer::new(3, 64),
        store,
        adapter: &adapter,
    };

    let tx = mcp.ok("begin_tx", json!({}))["tx_id"].as_u64().unwrap();
    mcp.ok(
        "write_symbol",
        json!({
            "tx_id": tx,
            "symbol_id": total,
            "body": "pub fn workspace_total() -> u32 { lib_a::scale(7) }",
        }),
    );
    mcp.ok(
        "commit",
        json!({ "tx_id": tx, "message": "Add a cross-crate call" }),
    );

    let callers = mcp.ok("callers", json!({ "symbol_id": scale }));
    let selected = mcp.ok(
        "find_impacted_tests",
        json!({ "ref": "main", "symbol_ids": [scale] }),
    );
    drop(mcp);
    fs::remove_dir_all(&tmp).unwrap();

    assert!(
        callers["callers"]
            .as_array()
            .unwrap()
            .iter()
            .any(|caller| caller["symbol_id"] == total),
        "{callers}"
    );
    // The adapter resolved the workspace (`app_b` -> `lib_a`), so the cross-crate caller is an
    // ordinary edge: exactly the dependent crate's test runs, no full-suite fallback.
    let tests: Vec<&Value> = selected["tests"].as_array().unwrap().iter().collect();
    assert_eq!(tests.len(), 1, "{selected}");
    assert_eq!(tests[0]["symbol_id"], test, "{selected}");
    assert_eq!(
        selected["fallback_to_full"].as_bool(),
        Some(false),
        "{selected}"
    );
}

/// One cross-crate impact case: files written over the two-crate workspace (whose `app_b` has a
/// `checks_total` integration test of `app_b::workspace_total`), and whether editing `scale`
/// must fall back (`Some(reason fragment)`) or select exactly `checks_total` (`None`).
struct CrossCrateCase {
    name: &'static str,
    files: &'static [(&'static str, &'static str)],
    fallback: Option<&'static str>,
}

const CROSS_CRATE_CASES: &[CrossCrateCase] = &[
    CrossCrateCase {
        name: "qualified path",
        files: &[(
            "crates/app_b/src/lib.rs",
            "pub fn workspace_total() -> u32 {\n    lib_a::scale(7)\n}\n",
        )],
        fallback: None,
    },
    CrossCrateCase {
        name: "aliased import",
        files: &[(
            "crates/app_b/src/lib.rs",
            "use lib_a::scale as times_two;\n\npub fn workspace_total() -> u32 {\n    times_two(7)\n}\n",
        )],
        fallback: None,
    },
    CrossCrateCase {
        name: "pub use re-export",
        files: &[
            (
                "crates/lib_a/src/lib.rs",
                "pub mod inner;\npub mod old;\n\npub use inner::scale;\n",
            ),
            (
                "crates/lib_a/src/inner.rs",
                "pub fn scale(x: u32) -> u32 {\n    x * 2\n}\n",
            ),
            (
                "crates/app_b/src/lib.rs",
                "pub fn workspace_total() -> u32 {\n    lib_a::scale(7)\n}\n",
            ),
        ],
        fallback: None,
    },
    CrossCrateCase {
        name: "glob import",
        files: &[(
            "crates/app_b/src/lib.rs",
            "use lib_a::*;\n\npub fn workspace_total() -> u32 {\n    scale(7)\n}\n",
        )],
        fallback: Some("glob-imports `lib_a::…::*`"),
    },
    CrossCrateCase {
        name: "trait method dispatch",
        files: &[
            (
                "crates/lib_a/src/lib.rs",
                "pub mod old;\n\npub fn scale(x: u32) -> u32 {\n    x * 2\n}\n\npub trait Shape {\n    fn area(&self) -> u32;\n}\n\npub struct Square(pub u32);\n\nimpl Shape for Square {\n    fn area(&self) -> u32 {\n        scale(self.0)\n    }\n}\n",
            ),
            (
                "crates/app_b/src/lib.rs",
                "use lib_a::Shape;\n\npub fn workspace_total() -> u32 {\n    lib_a::Square(7).area()\n}\n",
            ),
        ],
        fallback: Some("is a trait impl"),
    },
    CrossCrateCase {
        name: "macro call",
        files: &[
            (
                "crates/lib_a/src/lib.rs",
                "pub mod old;\n\npub fn scale(x: u32) -> u32 {\n    x * 2\n}\n\n#[macro_export]\nmacro_rules! doubled {\n    ($x:expr) => {\n        $crate::scale($x)\n    };\n}\n",
            ),
            (
                "crates/app_b/src/lib.rs",
                "pub fn workspace_total() -> u32 {\n    lib_a::doubled!(7)\n}\n",
            ),
        ],
        fallback: Some("is a macro"),
    },
    CrossCrateCase {
        name: "unresolved cross-crate path",
        files: &[
            (
                "crates/lib_a/src/lib.rs",
                "pub mod old;\n\npub fn scale(x: u32) -> u32 {\n    x * 2\n}\n\nmacro_rules! expose {\n    ($name:ident) => {\n        pub mod generated {\n            pub use super::$name;\n        }\n    };\n}\n\nexpose!(scale);\n",
            ),
            (
                "crates/app_b/src/lib.rs",
                "pub fn workspace_total() -> u32 {\n    lib_a::generated::scale(7)\n}\n",
            ),
        ],
        fallback: Some("names `lib_a::…::scale`"),
    },
];

/// Soundness matrix of cross-crate selection on a real adapter import: callers the graph resolves
/// (qualified paths, aliases, `pub use` re-exports) narrow to the dependent crate's test; glob
/// imports, trait dispatch, macro expansion and references the graph could not resolve fall back.
#[test]
fn rust_cross_crate_impact_soundness_matrix() {
    let _guard = engine_test_guard();
    let tmp = unique_tmp("cross_crate_matrix");
    let adapter = spawn_rs_adapter(&tmp.join("scratch"));
    for case in CROSS_CRATE_CASES {
        let repo = tmp.join(case.name.replace(' ', "_"));
        write_two_crate_workspace(&repo);
        write_file(
            &repo,
            "crates/app_b/tests/workspace.rs",
            "#[test]\nfn checks_total() {\n    app_b::workspace_total();\n}\n",
        );
        fs::remove_file(repo.join("crates/app_b/src/other.rs")).unwrap();
        for (path, text) in case.files {
            write_file(&repo, path, text);
        }
        let snapshot = adapter.import_repo(repo.to_str().unwrap()).unwrap();
        let scale = find_sym(&snapshot, "scale").symbol_id.clone();
        let test = find_sym(&snapshot, "checks_total").symbol_id.clone();
        let mut store = SqliteStore::open(repo.join("impact.sace.db"), 8).unwrap();
        store.ensure_root(snapshot, "main").unwrap();
        let mut mcp = Mcp {
            server: McpServer::new(3, 64),
            store,
            adapter: &adapter,
        };
        let selected = mcp.ok(
            "find_impacted_tests",
            json!({ "ref": "main", "symbol_ids": [scale] }),
        );
        let name = case.name;
        let fallback = selected["fallback_to_full"].as_bool();
        let reason = selected["fallback_reason"].as_str().unwrap_or_default();
        match case.fallback {
            None => {
                assert_eq!(fallback, Some(false), "{name}: {selected}");
                let tests: Vec<&Value> = selected["tests"].as_array().unwrap().iter().collect();
                assert_eq!(tests.len(), 1, "{name}: {selected}");
                assert_eq!(tests[0]["symbol_id"], test, "{name}: {selected}");
            }
            Some(fragment) => {
                assert_eq!(fallback, Some(true), "{name}: {selected}");
                assert!(reason.contains(fragment), "{name}: {selected}");
            }
        }
    }
    drop(adapter);
    fs::remove_dir_all(&tmp).unwrap();
}

#[test]
fn rust_commits_validate_a_new_workspace_crate_and_manifests_from_the_graph() {
    use sace_adapter_text::TextAdapter;
    use sace_engine::router::RouterAdapter;

    let _guard = engine_test_guard();
    let tmp = unique_tmp("graph_manifests");
    let repo = tmp.join("repo");
    let app = repo.join("app");
    let unused = repo.join("unused");
    let workspace = "[workspace]\nmembers = [\"app\", \"unused\"]\nresolver = \"2\"\n";
    let app_cargo = "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n";
    let unused_cargo = app_cargo.replace("name = \"app\"", "name = \"unused\"");
    for (dir, manifest) in [(&app, app_cargo), (&unused, &unused_cargo)] {
        fs::create_dir_all(dir.join("src")).unwrap();
        fs::write(dir.join("Cargo.toml"), manifest).unwrap();
        fs::write(dir.join("src/lib.rs"), "pub fn answer() -> u32 { 0 }\n").unwrap();
    }
    fs::write(repo.join("Cargo.toml"), workspace).unwrap();
    let disk_before = tree_digest(&repo);

    let rust = spawn_rs_adapter(&tmp.join("scratch"));
    let rust_snapshot = rust.import_repo(repo.to_str().unwrap()).unwrap();
    let app_id = ctr_by_path(&rust_snapshot, "app/src/lib.rs").members[0].clone();
    let text = TextAdapter::with_patterns(["Cargo.toml", "**/Cargo.toml"]).unwrap();
    let files = [
        "Cargo.toml".into(),
        "app/Cargo.toml".into(),
        "unused/Cargo.toml".into(),
    ];
    let manifests = text.import_files(repo.to_str().unwrap(), &files).unwrap();
    let root_manifest = ctr_by_path(&manifests, "Cargo.toml").members[0].clone();
    let app_manifest = ctr_by_path(&manifests, "app/Cargo.toml").members[0].clone();
    let snapshot = RouterAdapter::merge_language_snapshots(vec![
        ("rust".into(), rust_snapshot),
        ("text".into(), manifests),
    ])
    .unwrap();
    let mut router = RouterAdapter::new();
    router.register("rust", Box::new(rust));
    router.register_fallback("text", Box::new(text));
    let mut store = SqliteStore::open(tmp.join("repo.db"), 8).unwrap();
    store.ensure_root(snapshot, "main").unwrap();
    let mut mcp = Mcp {
        server: McpServer::new(3, 64),
        store,
        adapter: &router,
    };

    let tx = mcp.ok("begin_tx", json!({}))["tx_id"].as_u64().unwrap();
    mcp.ok(
        "stage_batch",
        json!({"tx_id": tx, "ops": [
            {"op": "write_symbol", "symbol_id": root_manifest,
                "body": workspace.replace("\"unused\"", "\"unused\", \"new_dep\"")},
            {"op": "write_symbol", "symbol_id": app_manifest,
                "body": format!("{app_cargo}\n[dependencies]\nnew_dep = {{ path = \"../new_dep\" }}\n")},
            {"op": "create_container", "path": "new_dep/Cargo.toml", "language": "text"},
            {"op": "create_symbol", "path": "new_dep/Cargo.toml",
                "body": app_cargo.replace("name = \"app\"", "name = \"new_dep\"")},
            {"op": "create_container", "path": "new_dep/src/lib.rs", "language": "rust"},
            {"op": "create_symbol", "path": "new_dep/src/lib.rs",
                "body": "pub fn value() -> u32 { 42 }"},
            {"op": "write_symbol", "symbol_id": app_id,
                "body": "pub fn answer() -> u32 { new_dep::value() }"}
        ]}),
    );
    mcp.ok("commit", json!({"tx_id": tx}));
    assert_eq!(tree_digest(&repo), disk_before);

    let tx = mcp.ok("begin_tx", json!({}))["tx_id"].as_u64().unwrap();
    mcp.ok(
        "write_symbol",
        json!({
            "tx_id": tx,
            "symbol_id": app_id,
            "body": "pub fn answer() -> u32 { new_dep::value() + 1 }"
        }),
    );
    mcp.ok("commit", json!({"tx_id": tx}));
    assert_eq!(tree_digest(&repo), disk_before);
    assert!(!repo.join("new_dep").exists());
    drop(mcp);
    drop(router);
    fs::remove_dir_all(tmp).unwrap();
}

const IMPL_METHODS_RS: &str = concat!(
    "// Keep this header: €\n\n",
    "pub struct Foo;\n\n",
    "#[allow(dead_code)]\n",
    "impl Foo { // Keep the opening comment.\n",
    "    #![allow(unused)]\n\n",
    "    /// Alpha docs.\n",
    "    pub fn alpha(&self) -> u32 {\n",
    "        10\n",
    "    } // Keep the trailing comment.\n\n",
    "    // Keep this gap and its blank line.\n\n",
    "\t#[cfg(not(any()))]\n",
    "\tpub fn beta(&self) -> u32 {\n",
    "\t    20\n",
    "\t}\n\n",
    "    // Keep the closing comment.\n",
    "}\n\n",
    "pub fn calls_alpha(foo: &Foo) -> u32 {\n",
    "    foo.alpha()\n",
    "}\n\n",
    "pub fn calls_beta(foo: &Foo) -> u32 {\n",
    "    foo.beta()\n",
    "}\n",
);

fn impl_methods_fixture(tmp: &Path) -> (StdioAdapter, Snapshot) {
    let repo = tmp.join("repo");
    write_file(&repo, "Cargo.toml", CARGO_TOML);
    write_file(&repo, "src/lib.rs", IMPL_METHODS_RS);
    let adapter = spawn_rs_adapter(&tmp.join("scratch"));
    let snapshot = adapter.import_repo(repo.to_str().unwrap()).unwrap();
    (adapter, snapshot)
}

#[test]
fn rust_impl_disjoint_method_transactions_rebase_and_preserve_bytes() {
    let tmp = unique_tmp("impl_mvcc");
    let (adapter, base) = impl_methods_fixture(&tmp);
    let parent = find_sym(&base, "impl_Foo");
    let alpha = find_sym(&base, "alpha");
    let beta = find_sym(&base, "beta");
    assert_eq!(alpha.parent_id.as_deref(), Some(parent.symbol_id.as_str()));
    assert_eq!(beta.parent_id.as_deref(), Some(parent.symbol_id.as_str()));
    assert!(alpha.order_rank < beta.order_rank);
    let projection = adapter
        .project_container(&base, &parent.container_id)
        .unwrap();
    assert_eq!(
        projection.files["src/lib.rs"].as_bytes(),
        IMPL_METHODS_RS.as_bytes()
    );

    let mut store = SqliteStore::open_in_memory(2).unwrap();
    store.ensure_root(base.clone(), "main").unwrap();
    let mut engine = CommitEngine::new(2);
    let tx_alpha = engine.begin_tx(&mut store, "alpha-agent", "main").unwrap();
    let tx_beta = engine.begin_tx(&mut store, "beta-agent", "main").unwrap();

    for (tx, method, old, new) in [(tx_alpha, alpha, "10", "101"), (tx_beta, beta, "20", "202")] {
        let mut edit = method.clone();
        assert!(edit.body.contains(old), "method body: {}", edit.body);
        edit.body = edit.body.replace(old, new);
        let diagnostics = engine
            .stage_write(&store, &adapter, tx, edit, BTreeSet::new())
            .unwrap();
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
    }

    let alpha_commit = engine.commit(&mut store, &adapter, tx_alpha).unwrap();
    let rebased = engine.rebase_tx(&mut store, &adapter, tx_beta).unwrap();
    assert_eq!(rebased.new_base_commit, alpha_commit.commit_id);
    assert!(rebased.conflicting_symbols.is_empty(), "{rebased:?}");
    assert!(rebased.conflicting_containers.is_empty(), "{rebased:?}");
    assert!(rebased.advisory_diagnostics.is_empty(), "{rebased:?}");
    let beta_commit = engine.commit(&mut store, &adapter, tx_beta).unwrap();
    assert_eq!(beta_commit.parents, vec![alpha_commit.commit_id]);

    let (_, head) = store.head_snapshot("main").unwrap();
    assert_eq!(head.symbols[&parent.symbol_id], *parent);
    let project = adapter
        .project_container(&head, &parent.container_id)
        .unwrap();
    let expected = IMPL_METHODS_RS.replace("10", "101").replace("20", "202");
    assert_eq!(project.files["src/lib.rs"].as_bytes(), expected.as_bytes());
    fs::remove_dir_all(&tmp).unwrap();
}

#[test]
fn rust_impl_calls_and_scoped_diagnostics_target_child_methods() {
    let tmp = unique_tmp("impl_scope");
    let (adapter, base) = impl_methods_fixture(&tmp);
    let alpha = find_sym(&base, "alpha");
    let beta = find_sym(&base, "beta");
    let alpha_caller = find_sym(&base, "calls_alpha");
    let beta_caller = find_sym(&base, "calls_beta");
    assert!(has_edge(alpha_caller, &alpha.symbol_id, EdgeKind::Calls));
    assert!(has_edge(beta_caller, &beta.symbol_id, EdgeKind::Calls));
    assert_eq!(
        adapter.impacted(&base, &alpha.symbol_id),
        BTreeSet::from([alpha_caller.symbol_id.clone()])
    );
    assert_eq!(
        adapter.impacted(&base, &beta.symbol_id),
        BTreeSet::from([beta_caller.symbol_id.clone()])
    );

    let mut store = SqliteStore::open_in_memory(2).unwrap();
    store.ensure_root(base.clone(), "main").unwrap();
    let mut engine = CommitEngine::new(2);
    let tx = engine.begin_tx(&mut store, "scope-agent", "main").unwrap();
    let mut changed = alpha.clone();
    changed.body = alpha
        .body
        .replace("alpha(&self)", "alpha(&self, value: u32)")
        .replace("10", "value");
    engine
        .stage_write(&store, &adapter, tx, changed, BTreeSet::new())
        .unwrap();
    let Err(CommitError::ValidationFailed(diagnostics)) = engine.commit(&mut store, &adapter, tx)
    else {
        panic!("a signature change with a stale caller must fail validation");
    };
    assert!(!diagnostics.is_empty());
    assert!(
        diagnostics.iter().all(|diag| {
            diag.symbol_id == alpha_caller.symbol_id && diag.message.contains("E0061")
        }),
        "{diagnostics:?}"
    );
    engine.abort(&mut store, tx).unwrap();

    let broken_body = beta.body.replace("20", "false");
    let broken = with_body(&base, &beta.symbol_id, &broken_body);
    let diagnostics = adapter
        .validate_scoped(&broken, &BTreeSet::from([beta.symbol_id.clone()]))
        .expect_err("the changed method must fail type checking");
    let expected_line = u32::try_from(
        broken_body
            .lines()
            .position(|line| line.contains("false"))
            .unwrap()
            + 1,
    )
    .unwrap();
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    assert_eq!(diagnostics[0].symbol_id, beta.symbol_id);
    assert_eq!(diagnostics[0].line, expected_line);
    assert!(diagnostics[0].message.contains("E0308"), "{diagnostics:?}");
    fs::remove_dir_all(&tmp).unwrap();
}

#[test]
fn rust_impl_associated_call_rename_preserves_method_identity() {
    let tmp = unique_tmp("impl_rename");
    let repo = tmp.join("repo");
    let source = IMPL_METHODS_RS.replace("foo.alpha()", "Foo::alpha(foo)");
    write_file(&repo, "Cargo.toml", CARGO_TOML);
    write_file(&repo, "src/lib.rs", &source);
    let adapter = spawn_rs_adapter(&tmp.join("scratch"));
    let base = adapter.import_repo(repo.to_str().unwrap()).unwrap();
    let alpha = find_sym(&base, "alpha");
    let beta = find_sym(&base, "beta");
    let caller = find_sym(&base, "calls_alpha");
    assert!(has_edge(caller, &alpha.symbol_id, EdgeKind::Calls));

    let mut store = SqliteStore::open_in_memory(2).unwrap();
    store.ensure_root(base.clone(), "main").unwrap();
    let mut mcp = Mcp {
        server: McpServer::new(2, 10),
        store,
        adapter: &adapter,
    };
    let tx = mcp.ok("begin_tx", json!({}))["tx_id"].as_u64().unwrap();
    mcp.ok(
        "rename_symbol",
        json!({ "tx_id": tx, "symbol_id": alpha.symbol_id, "new_name": "first" }),
    );
    mcp.ok("commit", json!({ "tx_id": tx }));
    let (_, head) = mcp.store.head_snapshot("main").unwrap();
    let renamed = &head.symbols[&alpha.symbol_id];
    assert_eq!(renamed.display_name, "first");
    assert_eq!(renamed.parent_id, alpha.parent_id);
    assert_eq!(head.symbols[&beta.symbol_id], *beta);
    assert!(
        head.symbols[&caller.symbol_id]
            .body
            .contains("Foo::first(foo)")
    );
    assert!(has_edge(
        &head.symbols[&caller.symbol_id],
        &renamed.symbol_id,
        EdgeKind::Calls
    ));
    fs::remove_dir_all(&tmp).unwrap();
}

/// `axum/src/util.rs` (issue #278): two `impl` blocks of ONE file each define `pub fn new`.
const AXUM_UTIL_RS: &str = r"pub struct PercentDecodedStr(String);

impl PercentDecodedStr {
    pub fn new(s: &str) -> Option<Self> {
        Some(Self(s.to_owned()))
    }

    pub fn as_str(&self) -> &str {
        &self.0
    }
}

pub struct MapIntoResponse<F> {
    pub inner: F,
}

impl<F> MapIntoResponse<F> {
    pub fn new(inner: F) -> Self {
        Self { inner }
    }
}
";

/// Issue #278 through the real Rust sidecar and the unchanged `McpServer`: the two `new` methods
/// share container, namespace and name but not their `impl` parent, so editing either commits
/// (it failed with a false `scope collision` before #278), while a second `fn new` created inside
/// the SAME `impl PercentDecodedStr` is still refused as a `ScopeCollision`.
#[test]
fn rust_same_named_methods_of_sibling_impls_commit_but_same_impl_duplicate_collides() {
    let _guard = engine_test_guard();
    let tmp = unique_tmp("scope_parent");
    let repo = tmp.join("repo");
    write_file(
        &repo,
        "Cargo.toml",
        "[package]\nname = \"axum_util\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    );
    write_file(&repo, "src/lib.rs", "pub mod util;\n");
    write_file(&repo, "src/util.rs", AXUM_UTIL_RS);
    let adapter = spawn_rs_adapter(&tmp.join("scratch"));
    let snap = adapter.import_repo(repo.to_str().unwrap()).unwrap();
    let news: Vec<&SymbolVersion> = snap
        .live_symbols()
        .map(|(_, sv)| sv)
        .filter(|sv| sv.display_name == "new")
        .collect();
    let [a, b] = news.as_slice() else {
        panic!("expected two `new` methods, got {news:?}");
    };
    // The exact #278 shape: one container + namespace + name, distinct `impl` parents.
    assert_eq!(
        (&a.container_id, &a.namespace),
        (&b.container_id, &b.namespace)
    );
    assert!(a.parent_id.is_some() && b.parent_id.is_some());
    assert_ne!(a.parent_id, b.parent_id);
    let in_impl = |sv: &SymbolVersion, ty: &str| {
        snap.symbols[sv.parent_id.as_deref().unwrap()]
            .body
            .contains(ty)
    };
    let (percent_new, map_new) = if in_impl(a, "impl PercentDecodedStr") {
        (a.symbol_id.clone(), b.symbol_id.clone())
    } else {
        (b.symbol_id.clone(), a.symbol_id.clone())
    };
    assert!(in_impl(
        &snap.symbols[&map_new],
        "impl<F> MapIntoResponse<F>"
    ));

    let mut store = SqliteStore::open(tmp.join("util.sace.db"), 8).unwrap();
    store.ensure_root(snap.clone(), "main").unwrap();
    let mut mcp = Mcp {
        server: McpServer::new(3, 64),
        store,
        adapter: &adapter,
    };
    for (sid, body) in [
        (
            &percent_new,
            "pub fn new(s: &str) -> Option<Self> {\n        (!s.is_empty()).then(|| Self(s.to_owned()))\n    }",
        ),
        (
            &map_new,
            "pub fn new(inner: F) -> Self {\n        Self { inner: inner }\n    }",
        ),
    ] {
        let tx = mcp.ok("begin_tx", json!({}))["tx_id"].as_u64().unwrap();
        mcp.ok(
            "write_symbol",
            json!({ "tx_id": tx, "symbol_id": sid, "body": body }),
        );
        let (ok, result) = mcp.tool("commit", json!({ "tx_id": tx }));
        assert!(
            ok,
            "editing `{sid}` must not be a scope collision: {result}"
        );
        let read = mcp.ok("read_symbol", json!({ "symbol_id": sid }));
        assert_eq!(read["symbol"]["body"].as_str(), Some(body));
    }

    // A second `fn new` inside `impl PercentDecodedStr` (same parent as the imported one) is a
    // genuine duplicate: `create_symbol` refuses it, at the base and in Phase 2 at commit.
    let mut dup = snap.symbols[&percent_new].clone();
    dup.symbol_id = format!("{percent_new}_dup");
    dup.body = "pub fn new() -> Self {\n        Self(String::new())\n    }".into();
    dup.order_rank += 1;
    dup.rehash();
    let mut engine = CommitEngine::new(1);
    let tx = engine
        .begin_tx(&mut mcp.store, "dup-agent", "main")
        .unwrap();
    match engine.stage_create_symbol(&mcp.store, &adapter, tx, dup.clone(), None) {
        Err(CommitError::ScopeCollision { key, existing }) => {
            assert_eq!(existing, percent_new);
            assert_eq!(key.parent_id, dup.parent_id);
        }
        other => panic!("a duplicate `new` in one impl must collide: {other:?}"),
    }
    engine.abort(&mut mcp.store, tx).unwrap();
    assert_ne!(
        snap.symbols[&percent_new].scope_key(),
        snap.symbols[&map_new].scope_key()
    );
    let _ = fs::remove_dir_all(&tmp);
}

/// #279: the Rust sidecar answers `parse_in_memory` itself (so `write_file` never materializes a
/// scratch checkout for it), with exactly the snapshot `import_files` yields for a checkout
/// holding only that file; a path the walk skips imports nothing, as on disk.
#[test]
fn rust_parse_in_memory_matches_a_single_file_scratch_import() {
    let scratch = unique_tmp("parse_in_memory_scratch");
    let adapter = spawn_rs_adapter(&scratch);
    for (rel, src) in [
        ("src/money.rs", MONEY_RS),
        ("src/tax.rs", TAX_RS),
        ("src/lib.rs", LIB_RS),
    ] {
        let memory = adapter
            .parse_in_memory(rel, src)
            .unwrap_or_else(|e| panic!("{rel}: the Rust sidecar parses in memory: {e}"));
        let checkout = unique_tmp("parse_in_memory_checkout");
        write_file(&checkout, rel, src);
        let disk = adapter
            .import_files(checkout.to_str().unwrap(), &[rel.to_string()])
            .unwrap();
        let _ = fs::remove_dir_all(&checkout);
        assert_eq!(memory, disk, "{rel}");
        assert_eq!(memory.containers.len(), 1, "{rel}");
        assert!(!memory.symbols.is_empty(), "{rel}");
    }
    let skipped = adapter.parse_in_memory("notes.txt", MONEY_RS).unwrap();
    assert!(skipped.containers.is_empty() && skipped.symbols.is_empty());
    let _ = fs::remove_dir_all(&scratch);
}
