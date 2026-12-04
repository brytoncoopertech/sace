//! Direct `rustc` engine: capture the exact `rustc` invocation Cargo uses for every primary unit
//! once (this very binary acts as `RUSTC_WRAPPER`), then replay `rustc` directly on warm edits —
//! no `cargo` process, no manifest/lockfile resolution, no fingerprint walk — for the same
//! `StaticSound` verdict, borrowck included.
//!
//! `invDirectRustcCoherent`: a captured invocation is only replayed while its dependency
//! fingerprint (mirror `Cargo.toml` / `Cargo.lock` / cargo config, the `rustc` binary, every
//! dependency artifact Cargo reported for the capture build, every non-local `--extern`, every
//! `-L` dir and `OUT_DIR`, every crate root) is identical to the one recorded at capture time.
//! Any drift, any crate-loader error, any unexpected exit drops the entry and re-captures through
//! a real `cargo check`.
//!
//! Primary proc-macro crates: the unit that LINKS a proc-macro (`--crate-type proc-macro`,
//! `--emit=…link`) is "pinned": never replayed, dependents keep loading the captured `.dylib`, and
//! the content of every source its dep-info lists (plus its `Cargo.toml`) is part of the
//! fingerprint. Editing the proc-macro crate therefore re-captures through cargo, while edits to
//! the crates that only USE it replay directly. A proc-macro linking another primary unit, or one
//! without readable dep-info, is never cached.

use crate::check::compiler_path;
use crate::model::sha256_hex;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Stdio;

/// When set, this binary runs as a `RUSTC_WRAPPER` and records primary-unit invocations here.
pub(crate) const CAPTURE_ENV: &str = "SACE_RS_CAPTURE_OUT";

/// Bounded flag cache: one entry per (scratch mirror, target set); LRU eviction above this.
pub(crate) const MAX_FLAG_CACHE: usize = 16;

/// Never replayed: wrapper plumbing and jobserver handles that only exist inside a cargo run.
const STRIPPED_ENV: &[&str] = &[
    "RUSTC_WRAPPER",
    "RUSTC_WORKSPACE_WRAPPER",
    CAPTURE_ENV,
    "CARGO_MAKEFLAGS",
    "MAKEFLAGS",
    "MFLAGS",
];

/// rustc errors that mean "the dependency artifacts on disk no longer match the captured flags".
const LOADER_ERROR_CODES: &[&str] = &[
    "E0460", "E0461", "E0462", "E0463", "E0464", "E0514", "E0519", "E0523", "E0786",
];

/// One exact `rustc` invocation recorded by the wrapper.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct Invocation {
    pub rustc: String,
    pub args: Vec<String>,
    pub cwd: String,
    pub env: BTreeMap<String, String>,
}

impl Invocation {
    /// Every value of `flag`, given either as `flag value` or `flag=value`.
    fn values(&self, flag: &str) -> Vec<&str> {
        let mut out = Vec::new();
        let mut it = self.args.iter();
        while let Some(a) = it.next() {
            if a == flag {
                if let Some(v) = it.next() {
                    out.push(v.as_str());
                }
            } else if let Some(v) = a.strip_prefix(flag).and_then(|r| r.strip_prefix('=')) {
                out.push(v);
            }
        }
        out
    }

    pub(crate) fn crate_name(&self) -> Option<&str> {
        self.values("--crate-name").first().copied()
    }

    fn extra_filename(&self) -> &str {
        self.values("-C")
            .into_iter()
            .find_map(|v| v.strip_prefix("extra-filename="))
            .unwrap_or("")
    }

    fn out_dir(&self) -> Option<&str> {
        self.values("--out-dir").first().copied()
    }

    /// `--extern name=path` pairs (bare `--extern name` sysroot crates are skipped).
    pub(crate) fn externs(&self) -> Vec<(&str, &str)> {
        self.values("--extern")
            .into_iter()
            .filter_map(|v| v.split_once('='))
            .collect()
    }

    /// `-L [kind=]path` search directories.
    fn lib_dirs(&self) -> Vec<&str> {
        self.values("-L")
            .into_iter()
            .map(|v| v.split_once('=').map_or(v, |(_, p)| p))
            .collect()
    }

    /// The positional crate-root source file.
    pub(crate) fn crate_root(&self) -> Option<&str> {
        let mut prev: Option<&str> = None;
        for a in &self.args {
            if !a.starts_with('-')
                && crate::import::is_rs_path(a)
                && !matches!(prev, Some("-o" | "--out-dir"))
            {
                return Some(a);
            }
            prev = Some(a);
        }
        None
    }

    /// Library artifacts this unit writes into its `--out-dir` (what dependents `--extern`).
    pub(crate) fn outputs(&self) -> Vec<String> {
        let (Some(dir), Some(name)) = (self.out_dir(), self.crate_name()) else {
            return Vec::new();
        };
        let extra = self.extra_filename();
        ["rmeta", "rlib"]
            .iter()
            .map(|ext| {
                compiler_path(
                    &Path::new(dir)
                        .join(format!("lib{name}{extra}.{ext}"))
                        .to_string_lossy(),
                )
            })
            .collect()
    }

    /// The unit that links a proc-macro crate's `.dylib` (`--crate-type proc-macro` with a `link`
    /// emit). Pinned: not replayed while the sources its dep-info lists are unchanged.
    pub(crate) fn is_pinned_proc_macro(&self) -> bool {
        self.values("--crate-type").contains(&"proc-macro")
            && self
                .values("--emit")
                .iter()
                .any(|e| e.split(',').any(|kind| kind == "link"))
    }

    /// Dynamic libraries a pinned proc-macro unit may write (what dependents `--extern`).
    pub(crate) fn pinned_outputs(&self) -> Vec<String> {
        if !self.is_pinned_proc_macro() {
            return Vec::new();
        }
        let (Some(dir), Some(name)) = (self.out_dir(), self.crate_name()) else {
            return Vec::new();
        };
        // Proc macros are always loaded by the host compiler.
        let filename = format!(
            "{}{name}{}{}",
            std::env::consts::DLL_PREFIX,
            self.extra_filename(),
            std::env::consts::DLL_SUFFIX,
        );
        vec![compiler_path(
            &Path::new(dir).join(filename).to_string_lossy(),
        )]
    }

    /// The dep-info file rustc writes for this unit (`<out-dir>/<name><extra>.d`).
    fn dep_info(&self) -> Option<PathBuf> {
        let (dir, name) = (self.out_dir()?, self.crate_name()?);
        Some(Path::new(dir).join(format!("{name}{}.d", self.extra_filename())))
    }

    /// A real crate unit of a primary package (not a build script, not a `--print` probe).
    pub(crate) fn is_primary_unit(&self) -> bool {
        match self.crate_name() {
            Some(n) => n != "___" && !n.starts_with("build_script_") && self.crate_root().is_some(),
            None => false,
        }
    }

    /// Redirect local outputs and let rustc find replayed crates through both direct
    /// `--extern` flags and transitive dependency lookup.
    pub(crate) fn direct_args(
        &self,
        out_dir: &Path,
        remap: &BTreeMap<String, String>,
    ) -> Vec<String> {
        let mut out = Vec::with_capacity(self.args.len() + 2);
        if !remap.is_empty() {
            out.push("-L".to_string());
            out.push(format!("dependency={}", out_dir.display()));
        }
        let mut it = self.args.iter();
        while let Some(a) = it.next() {
            if a == "--out-dir" {
                out.push(a.clone());
                if it.next().is_some() {
                    out.push(out_dir.to_string_lossy().to_string());
                }
            } else if a.starts_with("--out-dir=") {
                out.push(format!("--out-dir={}", out_dir.to_string_lossy()));
            } else if a == "--extern" {
                out.push(a.clone());
                if let Some(v) = it.next() {
                    match v.split_once('=') {
                        Some((name, p)) => {
                            if let Some(mapped) = remap.get(&compiler_path(p)) {
                                out.push(format!("{name}={mapped}"));
                            } else {
                                out.push(v.clone());
                            }
                        }
                        None => out.push(v.clone()),
                    }
                }
            } else {
                out.push(a.clone());
            }
        }
        out
    }
}

/// `RUSTC_WRAPPER` entry point: `sace-adapter-rs <rustc> <args...>` with `SACE_RS_CAPTURE_OUT`
/// set. Records the invocation of every primary unit, then runs the real `rustc` unchanged so
/// Cargo finishes the build (dependencies included) exactly as it would have.
pub(crate) fn wrapper_main(capture_dir: &Path, args: &[OsString]) -> i32 {
    let rustc = &args[1];
    let rest = &args[2..];
    if std::env::var_os("CARGO_PRIMARY_PACKAGE").is_some()
        && let Some(inv) = invocation_from_env(rustc, rest)
        && inv.is_primary_unit()
        && let Err(e) = record(capture_dir, &inv)
    {
        // Not fatal: the adapter sees no capture and simply stays on `cargo check`.
        eprintln!("sace-adapter-rs: could not record rustc invocation: {e}");
    }
    match sace_host::command(rustc).args(rest).status() {
        Ok(s) => s.code().unwrap_or(101),
        Err(e) => {
            eprintln!(
                "sace-adapter-rs: failed to exec rustc `{}`: {e}",
                rustc.to_string_lossy()
            );
            101
        }
    }
}

fn invocation_from_env(rustc: &OsString, rest: &[OsString]) -> Option<Invocation> {
    let args: Option<Vec<String>> = rest.iter().map(|a| a.to_str().map(String::from)).collect();
    let env = captured_env(std::env::vars_os())?;
    Some(Invocation {
        rustc: rustc.to_str()?.to_string(),
        args: args?,
        cwd: std::env::current_dir().ok()?.to_str()?.to_string(),
        env,
    })
}

fn record(dir: &Path, inv: &Invocation) -> Result<(), String> {
    fs::create_dir_all(dir).map_err(|e| e.to_string())?;
    let name = format!(
        "{}{}-{}",
        inv.crate_name().unwrap_or("unit"),
        inv.extra_filename(),
        std::process::id()
    );
    let tmp = dir.join(format!("{name}.tmp"));
    let bytes = serde_json::to_vec(inv).map_err(|e| e.to_string())?;
    fs::write(&tmp, bytes).map_err(|e| e.to_string())?;
    fs::rename(&tmp, dir.join(format!("{name}.json"))).map_err(|e| e.to_string())
}

/// Read every recorded invocation from a capture dir, deduplicated and dependency-ordered.
pub(crate) fn read_captures(dir: &Path) -> Result<Vec<Invocation>, String> {
    let mut files: Vec<PathBuf> = match fs::read_dir(dir) {
        Ok(rd) => rd
            .flatten()
            .map(|e| e.path())
            .filter(|p| p.extension().is_some_and(|x| x == "json"))
            .collect(),
        Err(_) => return Ok(Vec::new()),
    };
    files.sort();
    let mut units: Vec<Invocation> = Vec::new();
    for f in files {
        let bytes = fs::read(&f).map_err(|e| format!("read {}: {e}", f.display()))?;
        let inv: Invocation = serde_json::from_slice(&bytes)
            .map_err(|e| format!("bad capture {}: {e}", f.display()))?;
        if !units.contains(&inv) {
            units.push(inv);
        }
    }
    topo_sort(units)
}

/// Order units so every local `--extern` producer runs before its consumers.
pub(crate) fn topo_sort(units: Vec<Invocation>) -> Result<Vec<Invocation>, String> {
    let mut producer: BTreeMap<String, usize> = BTreeMap::new();
    for (i, u) in units.iter().enumerate() {
        for o in u.outputs() {
            producer.insert(o, i);
        }
    }
    let deps: Vec<BTreeSet<usize>> = units
        .iter()
        .enumerate()
        .map(|(i, u)| {
            u.externs()
                .iter()
                .filter_map(|(_, p)| producer.get(&compiler_path(p)).copied())
                .filter(|j| *j != i)
                .collect()
        })
        .collect();
    let mut done: BTreeSet<usize> = BTreeSet::new();
    let mut order = Vec::with_capacity(units.len());
    while order.len() < units.len() {
        let next = (0..units.len())
            .find(|i| !done.contains(i) && deps[*i].iter().all(|d| done.contains(d)))
            .ok_or("cyclic --extern graph between captured units")?;
        done.insert(next);
        order.push(next);
    }
    let mut slots: Vec<Option<Invocation>> = units.into_iter().map(Some).collect();
    Ok(order.into_iter().filter_map(|i| slots[i].take()).collect())
}

fn stat_line(p: &Path) -> String {
    match fs::metadata(p) {
        Ok(m) => {
            let mtime = m
                .modified()
                .ok()
                .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
                .map_or(0, |d| d.as_nanos());
            format!("{}|{}|{mtime}\n", p.display(), m.len())
        }
        Err(_) => format!("{}|missing\n", p.display()),
    }
}

fn content_line(p: &Path) -> String {
    match fs::read(p) {
        Ok(b) => format!("{}|{}\n", p.display(), sha256_hex(&b)),
        Err(_) => format!("{}|missing\n", p.display()),
    }
}

/// Every source file a pinned proc-macro unit was compiled from, read from its dep-info (paths
/// resolved against the unit's cwd). `Err` when the dep-info is missing or lists nothing: the
/// pinned `.dylib` could then go stale unnoticed, so the capture must not be cached.
pub(crate) fn proc_macro_sources(u: &Invocation) -> Result<Vec<PathBuf>, String> {
    let d = u.dep_info().ok_or_else(|| {
        format!(
            "proc-macro `{}` has no dep-info path",
            u.crate_name().unwrap_or("?")
        )
    })?;
    let text =
        fs::read_to_string(&d).map_err(|e| format!("proc-macro dep-info {}: {e}", d.display()))?;
    // Every dependency gets its own empty phony rule (`path:`); `#` lines are env / checksum notes.
    let mut out: Vec<PathBuf> = text
        .lines()
        .filter(|l| !l.starts_with('#'))
        .filter_map(|l| l.strip_suffix(':'))
        .map(|p| Path::new(&u.cwd).join(p.replace("\\ ", " ")))
        .collect();
    out.sort();
    out.dedup();
    if out.is_empty() {
        return Err(format!(
            "proc-macro dep-info {} lists no sources",
            d.display()
        ));
    }
    Ok(out)
}

/// The dependency fingerprint (`invDirectRustcCoherent`). Local unit outputs are excluded (they are
/// redirected to the scratch out dir and change by design); source files are excluded (they ARE
/// the edit being checked); everything a unit links against or is configured by is included.
pub(crate) fn fingerprint(
    mirror: &Path,
    units: &[Invocation],
    dep_artifacts: &BTreeSet<String>,
) -> String {
    let local: BTreeSet<String> = units.iter().flat_map(Invocation::outputs).collect();
    let mut s = String::new();
    for f in [
        "Cargo.toml",
        "Cargo.lock",
        ".cargo/config.toml",
        ".cargo/config",
        // The ancestor config mirrored one level up (`check::sync_ancestor_config`).
        "../.cargo/config.toml",
    ] {
        s.push_str(&content_line(&mirror.join(f)));
    }
    let mut stats: BTreeSet<String> = dep_artifacts
        .iter()
        .filter(|p| !local.contains(*p))
        .cloned()
        .collect();
    for u in units {
        _ = writeln!(
            s,
            "unit {}",
            sha256_hex(&serde_json::to_vec(u).unwrap_or_default())
        );
        stats.insert(u.rustc.clone());
        for (_, p) in u.externs() {
            if !local.contains(&compiler_path(p)) {
                stats.insert(p.to_string());
            }
        }
        for d in u.lib_dirs() {
            // Directory existence only: its mtime moves whenever ANY crate sharing the target dir
            // is built, which says nothing about this unit's inputs (those are stat'ed above).
            let ok = Path::new(d).is_dir();
            _ = writeln!(s, "L {d}|{ok}");
        }
        if let Some(root) = u.crate_root() {
            let p = Path::new(&u.cwd).join(root);
            _ = writeln!(s, "root {}|{}", p.display(), p.is_file());
        }
        if let Some(out) = u.env.get("OUT_DIR") {
            _ = writeln!(s, "OUT_DIR {out}|{}", Path::new(out).is_dir());
        }
        match build_script_inputs(u) {
            Ok(paths) => {
                for p in paths {
                    stat_tree(&p, &mut stats);
                }
            }
            Err(e) => _ = writeln!(s, "unsafe {e}"),
        }
        if u.is_pinned_proc_macro() {
            // Content, not mtimes: the mirror's overlay files are re-touched before captures.
            match proc_macro_sources(u) {
                Ok(paths) => {
                    for p in paths {
                        _ = write!(s, "pm {}", content_line(&p));
                    }
                }
                Err(e) => _ = writeln!(s, "unsafe {e}"),
            }
            if let Some(dir) = u.env.get("CARGO_MANIFEST_DIR") {
                _ = write!(s, "pm {}", content_line(&Path::new(dir).join("Cargo.toml")));
            }
        }
    }
    for p in &stats {
        s.push_str(&stat_line(Path::new(p)));
    }
    sha256_hex(s.as_bytes())
}

/// `p` plus, for a directory, every file below it (cargo's `rerun-if-changed` semantics).
fn stat_tree(p: &Path, stats: &mut BTreeSet<String>) {
    stats.insert(p.to_string_lossy().to_string());
    if !p.is_dir() {
        return;
    }
    let mut stack = vec![p.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let Ok(rd) = fs::read_dir(&dir) else { continue };
        for ent in rd.flatten() {
            let path = ent.path();
            if path.is_dir() {
                stack.push(path);
            } else {
                stats.insert(path.to_string_lossy().to_string());
            }
        }
    }
}

/// The files whose change makes cargo re-run a primary package's build script, read from the
/// build script's `output` next to `OUT_DIR`. `Err` when cargo would re-run it on ANY package
/// edit (no `rerun-if-*` directive) — replay can never reproduce that, so it must not be cached.
pub(crate) fn build_script_inputs(u: &Invocation) -> Result<Vec<PathBuf>, String> {
    let Some(out_dir) = u.env.get("OUT_DIR") else {
        return Ok(Vec::new());
    };
    let output = Path::new(out_dir)
        .parent()
        .map(|d| d.join("output"))
        .ok_or_else(|| format!("OUT_DIR `{out_dir}` has no parent"))?;
    let text = fs::read_to_string(&output)
        .map_err(|e| format!("build script output {}: {e}", output.display()))?;
    let pkg = PathBuf::from(u.env.get("CARGO_MANIFEST_DIR").unwrap_or(&u.cwd));
    let mut directives = 0usize;
    let mut paths = vec![output.clone()];
    for line in text.lines() {
        let Some(rest) = line
            .strip_prefix("cargo::")
            .or_else(|| line.strip_prefix("cargo:"))
        else {
            continue;
        };
        if let Some(p) = rest.strip_prefix("rerun-if-changed=") {
            directives += 1;
            paths.push(pkg.join(p));
        } else if rest.starts_with("rerun-if-env-changed=") {
            directives += 1; // the environment is part of the captured invocation
        }
    }
    if directives == 0 {
        return Err(format!(
            "build script of `{}` has no rerun-if directive (cargo re-runs it on every package edit)",
            u.crate_name().unwrap_or("?")
        ));
    }
    Ok(paths)
}

/// Replay is only sound if every `--extern` is another captured unit's redirected output, a
/// pinned proc-macro's `.dylib` (its sources fingerprinted by content), or a dependency artifact
/// cargo reported for the capture (anything else would be linked stale), and no build script
/// needs re-running. A pinned proc-macro must not link another primary unit: replay never
/// rebuilds its `.dylib`, so an edit to that unit would leave the macro stale.
pub(crate) fn replay_safe(
    units: &[Invocation],
    dep_artifacts: &BTreeSet<String>,
) -> Result<(), String> {
    let local: BTreeSet<String> = units.iter().flat_map(Invocation::outputs).collect();
    let pinned: BTreeSet<String> = units.iter().flat_map(Invocation::pinned_outputs).collect();
    for u in units {
        let macro_unit = u.is_pinned_proc_macro();
        for (name, p) in u.externs() {
            let key = compiler_path(p);
            if macro_unit && (local.contains(&key) || pinned.contains(&key)) {
                return Err(format!(
                    "proc-macro `{}` links the workspace unit {name}={p}",
                    u.crate_name().unwrap_or("?")
                ));
            }
            if !local.contains(&key) && !pinned.contains(&key) && !dep_artifacts.contains(&key) {
                return Err(format!(
                    "--extern {name}={p} is neither a replayed unit nor a reported dependency"
                ));
            }
        }
        build_script_inputs(u)?;
        if macro_unit {
            proc_macro_sources(u)?;
        }
    }
    Ok(())
}

/// Every dependency artifact a capture build reported (`compiler-artifact` lines, fresh or not),
/// excluding the primary units themselves (every package under `mirror`: a `--workspace` capture).
#[cfg(test)]
pub(crate) fn dependency_artifacts(cargo_stdout: &str, mirror: &Path) -> BTreeSet<String> {
    dependency_artifacts_by(cargo_stdout, |m| m.starts_with(mirror))
}

/// [`dependency_artifacts`] where `is_primary(manifest_path)` decides which packages are primary
/// (a `-p` capture: workspace members outside the selection are ordinary dependencies).
pub(crate) fn dependency_artifacts_by(
    cargo_stdout: &str,
    is_primary: impl Fn(&Path) -> bool,
) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for line in cargo_stdout.lines() {
        let Ok(v) = serde_json::from_str::<Value>(line) else {
            continue;
        };
        if v["reason"].as_str() != Some("compiler-artifact") {
            continue;
        }
        let primary = v["manifest_path"]
            .as_str()
            .is_some_and(|m| is_primary(Path::new(m)));
        let build_script = v["target"]["kind"]
            .as_array()
            .is_some_and(|k| k.iter().any(|x| x == "custom-build"));
        if primary && !build_script {
            continue;
        }
        for f in v["filenames"].as_array().into_iter().flatten() {
            if let Some(f) = f.as_str() {
                out.insert(compiler_path(f));
            }
        }
    }
    out
}

/// True if Cargo reported any primary unit as `fresh` (it did not run rustc, so it is missing
/// from the capture and the capture must not be trusted).
#[cfg(test)]
pub(crate) fn capture_incomplete(cargo_stdout: &str, mirror: &Path) -> bool {
    capture_incomplete_by(cargo_stdout, |m| m.starts_with(mirror))
}

/// [`capture_incomplete`] with an explicit primary-package predicate over `manifest_path`.
pub(crate) fn capture_incomplete_by(
    cargo_stdout: &str,
    is_primary: impl Fn(&Path) -> bool,
) -> bool {
    cargo_stdout.lines().any(|line| {
        let Ok(v) = serde_json::from_str::<Value>(line) else {
            return false;
        };
        v["reason"].as_str() == Some("compiler-artifact")
            && v["fresh"].as_bool() == Some(true)
            && v["manifest_path"]
                .as_str()
                .is_some_and(|m| is_primary(Path::new(m)))
            && !v["target"]["kind"]
                .as_array()
                .is_some_and(|k| k.iter().any(|x| x == "custom-build"))
    })
}

/// Replay every captured unit (except pinned proc-macros) with `rustc` directly. Returns rustc's JSON diagnostics (all
/// levels; the caller maps errors), or `Err` when the flags must be considered stale.
pub(crate) fn run_direct(units: &[Invocation], out_dir: &Path) -> Result<Vec<Value>, String> {
    // This scratch directory is shared by different captured unit sets. Only the
    // current replay's artifacts should be visible to the transitive crate loader.
    match fs::remove_dir_all(out_dir) {
        Ok(()) => {}
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => return Err(format!("remove {}: {e}", out_dir.display())),
    }
    fs::create_dir_all(out_dir).map_err(|e| format!("mkdir {}: {e}", out_dir.display()))?;
    let mut remap: BTreeMap<String, String> = BTreeMap::new();
    for u in units {
        for o in u.outputs() {
            if let Some(name) = Path::new(&o).file_name() {
                remap.insert(o.clone(), out_dir.join(name).to_string_lossy().to_string());
            }
        }
    }
    let mut failed: BTreeSet<String> = BTreeSet::new();
    let mut messages = Vec::new();
    // Pinned proc-macros keep their captured `.dylib` (sources fingerprinted by content).
    for u in units.iter().filter(|u| !u.is_pinned_proc_macro()) {
        if u.externs()
            .iter()
            .any(|(_, p)| failed.contains(&compiler_path(p)))
        {
            // Cargo never starts a unit whose local dependency failed; neither do we.
            failed.extend(u.outputs());
            continue;
        }
        let out = crate::check::background_command(&u.rustc)
            .args(u.direct_args(out_dir, &remap))
            .current_dir(&u.cwd)
            .env_clear()
            .envs(&u.env)
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::piped())
            .output()
            .map_err(|e| format!("failed to spawn `{}`: {e}", u.rustc))?;
        let stderr = String::from_utf8_lossy(&out.stderr);
        let mut errors = 0usize;
        for line in stderr.lines() {
            let Ok(v) = serde_json::from_str::<Value>(line) else {
                continue;
            };
            if v.get("$message_type")
                .and_then(Value::as_str)
                .is_some_and(|t| t != "diagnostic")
                || v.get("level").is_none()
            {
                continue;
            }
            if v["level"].as_str().is_some_and(|l| l.starts_with("error")) {
                errors += 1;
                if let Some(code) = v["code"]["code"].as_str()
                    && LOADER_ERROR_CODES.contains(&code)
                {
                    return Err(format!(
                        "rustc {code} (crate loader): dependency artifacts changed under the captured flags"
                    ));
                }
            }
            messages.push(v);
        }
        if !out.status.success() {
            if errors == 0 {
                let tail: Vec<&str> = stderr.lines().rev().take(8).collect();
                return Err(format!(
                    "rustc exited with {} without an error diagnostic: {}",
                    out.status,
                    tail.into_iter().rev().collect::<Vec<_>>().join(" | ")
                ));
            }
            failed.extend(u.outputs());
        }
    }
    Ok(messages)
}

/// One cached capture.
#[derive(Debug, Clone)]
pub(crate) struct Captured {
    pub units: Vec<Invocation>,
    pub dep_artifacts: BTreeSet<String>,
    pub fingerprint: String,
    last_used: u64,
}

/// Bounded LRU of captured flags (`MAX_FLAG_CACHE` entries, so RAM stays O(1)).
#[derive(Debug, Default)]
pub(crate) struct FlagCache {
    entries: BTreeMap<String, Captured>,
    tick: u64,
}

impl FlagCache {
    pub(crate) fn get(&mut self, key: &str) -> Option<Captured> {
        self.tick += 1;
        let t = self.tick;
        self.entries.get_mut(key).map(|e| {
            e.last_used = t;
            e.clone()
        })
    }

    pub(crate) fn insert(
        &mut self,
        key: String,
        units: Vec<Invocation>,
        dep_artifacts: BTreeSet<String>,
        fingerprint: String,
    ) {
        self.tick += 1;
        self.entries.insert(
            key,
            Captured {
                units,
                dep_artifacts,
                fingerprint,
                last_used: self.tick,
            },
        );
        while self.entries.len() > MAX_FLAG_CACHE {
            let Some(oldest) = self
                .entries
                .iter()
                .min_by_key(|(_, e)| e.last_used)
                .map(|(k, _)| k.clone())
            else {
                break;
            };
            self.entries.remove(&oldest);
        }
    }

    pub(crate) fn remove(&mut self, key: &str) {
        self.entries.remove(key);
    }

    #[cfg(test)]
    pub(crate) fn len(&self) -> usize {
        self.entries.len()
    }

    #[cfg(test)]
    pub(crate) fn contains(&self, key: &str) -> bool {
        self.entries.contains_key(key)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(unix)]
    #[test]
    fn non_unicode_environment_disables_exact_capture() {
        use std::os::unix::ffi::OsStringExt as _;

        let invalid = OsString::from_vec(vec![0xff]);
        assert!(captured_env([(OsString::from("INPUT"), invalid.clone())]).is_none());
        assert!(captured_env([(invalid.clone(), OsString::from("input"))]).is_none());
        assert_eq!(
            captured_env([(OsString::from("MFLAGS"), invalid)]),
            Some(BTreeMap::new())
        );
    }

    fn inv(name: &str, extra: &str, externs: &[&str]) -> Invocation {
        let mut args: Vec<String> = vec![
            "--crate-name".into(),
            name.into(),
            "--edition=2021".into(),
            "src/lib.rs".into(),
            "--error-format=json".into(),
            "--emit=dep-info,metadata".into(),
            "-C".into(),
            format!("extra-filename={extra}"),
            "--out-dir".into(),
            "/t/debug/deps".into(),
            "-C".into(),
            "incremental=/t/debug/incremental".into(),
            "-L".into(),
            "dependency=/t/debug/deps".into(),
        ];
        for e in externs {
            args.push("--extern".into());
            args.push((*e).into());
        }
        Invocation {
            rustc: "/tc/bin/rustc".into(),
            args,
            cwd: "/m".into(),
            env: BTreeMap::new(),
        }
    }

    #[test]
    fn parses_cargo_flags() {
        let u = inv(
            "checkout",
            "-abc",
            &["serde=/t/debug/deps/libserde-1.rmeta", "proc_macro"],
        );
        assert_eq!(u.crate_name(), Some("checkout"));
        assert_eq!(u.extra_filename(), "-abc");
        assert_eq!(u.out_dir(), Some("/t/debug/deps"));
        assert_eq!(u.crate_root(), Some("src/lib.rs"));
        assert_eq!(
            u.externs(),
            vec![("serde", "/t/debug/deps/libserde-1.rmeta")]
        );
        assert_eq!(u.lib_dirs(), vec!["/t/debug/deps"]);
        assert_eq!(
            u.outputs(),
            vec![
                "/t/debug/deps/libcheckout-abc.rmeta",
                "/t/debug/deps/libcheckout-abc.rlib"
            ]
        );
        assert!(u.is_primary_unit());
        let mut probe = u.clone();
        probe.args[1] = "___".into();
        assert!(!probe.is_primary_unit());
        let mut bs = u.clone();
        bs.args[1] = "build_script_build".into();
        assert!(!bs.is_primary_unit());
    }

    #[test]
    fn direct_args_redirect_out_dir_and_local_externs_only() {
        let lib = inv("checkout", "-a", &[]);
        let bin = inv(
            "cli",
            "-b",
            &[
                "checkout=/t/debug/deps/libcheckout-a.rmeta",
                "serde=/t/debug/deps/libserde-1.rmeta",
            ],
        );
        let mut remap = BTreeMap::new();
        for o in lib.outputs() {
            let name = Path::new(&o)
                .file_name()
                .unwrap()
                .to_string_lossy()
                .to_string();
            remap.insert(o, format!("/s/{name}"));
        }
        let args = bin.direct_args(Path::new("/s"), &remap);
        let joined = args.join(" ");
        assert!(joined.contains("--out-dir /s "), "{joined}");
        assert!(
            joined.contains("--extern checkout=/s/libcheckout-a.rmeta"),
            "{joined}"
        );
        assert!(
            joined.contains("--extern serde=/t/debug/deps/libserde-1.rmeta"),
            "{joined}"
        );
        assert!(
            joined.contains("-C incremental=/t/debug/incremental"),
            "{joined}"
        );
        assert_eq!(args[..2], ["-L", "dependency=/s"]);
        assert_eq!(
            args.len(),
            bin.args.len() + 2,
            "only the search path was added"
        );
        assert_eq!(
            bin.direct_args(Path::new("/s"), &BTreeMap::new()).len(),
            bin.args.len(),
            "no search path is needed without remapped artifacts"
        );
    }

    #[test]
    fn topo_sort_puts_producers_first() {
        let lib = inv("checkout", "-a", &[]);
        let bin = inv("cli", "-b", &["checkout=/t/debug/deps/libcheckout-a.rmeta"]);
        let order = topo_sort(vec![bin.clone(), lib.clone()]).unwrap();
        assert_eq!(order, vec![lib.clone(), bin.clone()]);
        let cyc_a = inv("a", "-a", &["b=/t/debug/deps/libb-b.rmeta"]);
        let cyc_b = inv("b", "-b", &["a=/t/debug/deps/liba-a.rmeta"]);
        assert!(topo_sort(vec![cyc_a, cyc_b]).is_err());
    }

    #[test]
    fn fingerprint_tracks_manifest_lock_and_dependency_artifacts() {
        let dir = std::env::temp_dir().join(format!("sace_rs_fp_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(dir.join("deps")).unwrap();
        fs::write(dir.join("Cargo.toml"), "[package]\nname = \"x\"\n").unwrap();
        let dep = dir.join("deps/libserde-1.rmeta");
        fs::write(&dep, "v1").unwrap();
        let dep_s = dep.to_string_lossy().to_string();
        let mut u = inv("x", "-a", &[]);
        u.args.push("--extern".into());
        u.args.push(format!("serde={dep_s}"));
        let arts: BTreeSet<String> = [dep_s.clone()].into_iter().collect();
        let units = vec![u];
        let fp0 = fingerprint(&dir, &units, &arts);
        assert_eq!(fp0, fingerprint(&dir, &units, &arts), "deterministic");

        fs::write(
            dir.join("Cargo.toml"),
            "[package]\nname = \"x\"\n[features]\nf = []\n",
        )
        .unwrap();
        let fp1 = fingerprint(&dir, &units, &arts);
        assert_ne!(fp0, fp1, "manifest edit invalidates");

        fs::write(dir.join("Cargo.lock"), "# lock").unwrap();
        let fp2 = fingerprint(&dir, &units, &arts);
        assert_ne!(fp1, fp2, "lockfile edit invalidates");

        fs::write(&dep, "v2-longer").unwrap();
        let fp3 = fingerprint(&dir, &units, &arts);
        assert_ne!(fp2, fp3, "rebuilt dependency artifact invalidates");

        fs::remove_file(&dep).unwrap();
        assert_ne!(
            fp3,
            fingerprint(&dir, &units, &arts),
            "deleted .rmeta invalidates"
        );

        // Unrelated files appearing in the shared deps dir do NOT invalidate.
        fs::write(&dep, "v2-longer").unwrap();
        let fp4 = fingerprint(&dir, &units, &arts);
        fs::write(dir.join("deps/libother-9.rmeta"), "noise").unwrap();
        assert_eq!(fp4, fingerprint(&dir, &units, &arts));
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn dependency_artifacts_and_freshness_from_cargo_json() {
        let mirror = Path::new("/m");
        let out = [
            r#"{"reason":"compiler-artifact","manifest_path":"/reg/serde/Cargo.toml","target":{"kind":["lib"]},"filenames":["/t/libserde-1.rmeta"],"fresh":true}"#,
            r#"{"reason":"compiler-artifact","manifest_path":"/m/Cargo.toml","target":{"kind":["custom-build"]},"filenames":["/t/build/x/build_script_build"],"fresh":true}"#,
            r#"{"reason":"compiler-artifact","manifest_path":"/m/Cargo.toml","target":{"kind":["lib"]},"filenames":["/t/libx-a.rmeta"],"fresh":false}"#,
            r#"{"reason":"build-finished","success":true}"#,
        ]
        .join("\n");
        let arts = dependency_artifacts(&out, mirror);
        assert!(arts.contains("/t/libserde-1.rmeta"));
        assert!(arts.contains("/t/build/x/build_script_build"));
        assert!(
            !arts.contains("/t/libx-a.rmeta"),
            "primary outputs are excluded"
        );
        assert!(!capture_incomplete(&out, mirror));
        let fresh_primary = out.replace(r#""fresh":false"#, r#""fresh":true"#);
        assert!(capture_incomplete(&fresh_primary, mirror));
    }

    #[test]
    fn replay_safety_rejects_unreported_externs_and_unbounded_build_scripts() {
        let lib = inv("checkout", "-a", &["serde=/t/debug/deps/libserde-1.rmeta"]);
        let bin = inv("cli", "-b", &["checkout=/t/debug/deps/libcheckout-a.rmeta"]);
        let arts: BTreeSet<String> = ["/t/debug/deps/libserde-1.rmeta".to_string()].into();
        assert!(replay_safe(&[lib.clone(), bin.clone()], &arts).is_ok());
        assert!(
            replay_safe(&[lib.clone(), bin], &BTreeSet::new()).is_err(),
            "serde unreported"
        );
        // A primary proc-macro's .dylib is not a replayed output: never cached.
        let user = inv("user", "-c", &["mac=/t/debug/deps/libmac-d.dylib"]);
        assert!(replay_safe(&[lib.clone(), user], &arts).is_err());

        let dir = std::env::temp_dir().join(format!("sace_rs_bs_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(dir.join("build/x-1/out")).unwrap();
        let mut with_bs = lib.clone();
        with_bs.env.insert(
            "OUT_DIR".into(),
            dir.join("build/x-1/out").to_string_lossy().to_string(),
        );
        with_bs.env.insert(
            "CARGO_MANIFEST_DIR".into(),
            dir.to_string_lossy().to_string(),
        );
        fs::write(dir.join("build/x-1/output"), "cargo:rustc-cfg=foo\n").unwrap();
        assert!(
            build_script_inputs(&with_bs).is_err(),
            "re-runs on every edit"
        );
        assert!(replay_safe(&[with_bs.clone()], &arts).is_err());
        fs::write(
            dir.join("build/x-1/output"),
            "cargo:rustc-cfg=foo\ncargo::rerun-if-changed=proto\ncargo:rerun-if-env-changed=X\n",
        )
        .unwrap();
        let inputs = build_script_inputs(&with_bs).unwrap();
        assert!(inputs.contains(&dir.join("proto")), "{inputs:?}");
        assert!(replay_safe(&[with_bs.clone()], &arts).is_ok());
        // A file under a rerun-if-changed dir is part of the fingerprint.
        fs::create_dir_all(dir.join("proto")).unwrap();
        let fp0 = fingerprint(&dir, &[with_bs.clone()], &arts);
        fs::write(dir.join("proto/a.proto"), "syntax").unwrap();
        assert_ne!(fp0, fingerprint(&dir, &[with_bs], &arts));
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn flag_cache_is_bounded_lru() {
        let mut c = FlagCache::default();
        for i in 0..MAX_FLAG_CACHE {
            c.insert(format!("k{i}"), Vec::new(), BTreeSet::new(), String::new());
        }
        assert!(
            c.get("k0").is_some(),
            "touch k0 so k1 becomes the LRU entry"
        );
        c.insert("new".into(), Vec::new(), BTreeSet::new(), String::new());
        assert_eq!(c.len(), MAX_FLAG_CACHE);
        assert!(c.contains("k0") && c.contains("new"));
        assert!(!c.contains("k1"), "least-recently-used entry evicted");
        c.remove("k0");
        assert!(c.get("k0").is_none());
    }

    #[test]
    fn capture_files_round_trip() {
        let dir = std::env::temp_dir().join(format!("sace_rs_cap_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let lib = inv("checkout", "-a", &[]);
        let bin = inv("cli", "-b", &["checkout=/t/debug/deps/libcheckout-a.rmeta"]);
        record(&dir, &bin).unwrap();
        record(&dir, &lib).unwrap();
        assert_eq!(read_captures(&dir).unwrap(), vec![lib, bin]);
        let _ = fs::remove_dir_all(&dir);
        assert!(read_captures(&dir).unwrap().is_empty());
    }
}

#[cfg(test)]
mod proc_macro_tests {
    use super::*;

    fn unit(name: &str, extra: &str, crate_type: &str, emit: &str, externs: &[&str]) -> Invocation {
        let mut args: Vec<String> = [
            "--crate-name",
            name,
            "--edition=2021",
            "src/lib.rs",
            "--crate-type",
            crate_type,
            emit,
            "-C",
            &format!("extra-filename={extra}"),
            "--out-dir",
            "/t/debug/deps",
        ]
        .iter()
        .map(|s| (*s).to_string())
        .collect();
        for e in externs {
            args.push("--extern".into());
            args.push((*e).into());
        }
        Invocation {
            rustc: "/tc/bin/rustc".into(),
            args,
            cwd: "/m".into(),
            env: BTreeMap::new(),
        }
    }

    #[test]
    fn only_the_linking_proc_macro_unit_is_pinned() {
        let link = unit("mac", "-l", "proc-macro", "--emit=dep-info,link", &[]);
        let check = unit("mac", "-c", "proc-macro", "--emit=dep-info,metadata", &[]);
        let lib = unit("user", "-u", "lib", "--emit=dep-info,metadata", &[]);
        assert!(link.is_pinned_proc_macro());
        assert!(
            !check.is_pinned_proc_macro(),
            "the check unit is replayed like a lib"
        );
        assert!(!lib.is_pinned_proc_macro());
        let expected = if cfg!(windows) {
            "/t/debug/deps/mac-l.dll"
        } else if cfg!(target_os = "macos") {
            "/t/debug/deps/libmac-l.dylib"
        } else {
            "/t/debug/deps/libmac-l.so"
        };
        assert_eq!(link.pinned_outputs(), [expected]);
        assert!(check.pinned_outputs().is_empty());
        assert_eq!(
            link.dep_info(),
            Some(PathBuf::from("/t/debug/deps/mac-l.d"))
        );
    }

    #[test]
    fn a_proc_macro_linking_a_workspace_unit_or_without_dep_info_is_never_cached() {
        let dep = unit("helper", "-h", "lib", "--emit=dep-info,metadata,link", &[]);
        let mac = unit(
            "mac",
            "-l",
            "proc-macro",
            "--emit=dep-info,link",
            &["helper=/t/debug/deps/libhelper-h.rlib"],
        );
        let err = replay_safe(&[dep, mac.clone()], &BTreeSet::new()).unwrap_err();
        assert!(err.contains("links the workspace unit"), "{err}");
        assert!(
            replay_safe(&[mac], &BTreeSet::new()).is_err(),
            "an unreported extern is never replayed either"
        );
        let lone = unit("mac", "-z", "proc-macro", "--emit=dep-info,link", &[]);
        let err = replay_safe(&[lone], &BTreeSet::new()).unwrap_err();
        assert!(err.contains("dep-info"), "{err}");
    }

    #[cfg(unix)]
    fn write(root: &Path, rel: &str, text: &str) {
        let p = root.join(rel);
        fs::create_dir_all(p.parent().unwrap()).unwrap();
        fs::write(p, text).unwrap();
    }

    /// Run a real `cargo check --workspace` over `ws` with a shell `RUSTC_WRAPPER` that logs every
    /// primary invocation, and rebuild the captured units from that log.
    #[cfg(unix)]
    fn capture(ws: &Path) -> (Vec<Invocation>, BTreeSet<String>, String) {
        use std::os::unix::fs::PermissionsExt as _;
        // One file per invocation: concurrent rustc processes never interleave their records.
        let log = ws.join("wrap-log");
        let _ = fs::remove_dir_all(&log);
        fs::create_dir_all(&log).unwrap();
        let wrapper = ws.join("wrap.sh");
        fs::write(
            &wrapper,
            "#!/bin/sh\nif [ -n \"$CARGO_PRIMARY_PACKAGE\" ]; then\n  f=$(mktemp \"$SACE_TEST_WRAPLOG/inv.XXXXXX\")\n  for a in \"$@\"; do printf '%s\\037' \"$a\"; done > \"$f\"\nfi\nexec \"$@\"\n",
        )
        .unwrap();
        fs::set_permissions(&wrapper, fs::Permissions::from_mode(0o755)).unwrap();
        let mut cmd = sace_host::command(crate::check::cargo_bin());
        for k in crate::check::CARGO_ENV_SCRUB {
            cmd.env_remove(k);
        }
        let out = cmd
            .args(["check", "--workspace", "--message-format=json", "--quiet"])
            .current_dir(ws)
            .env("CARGO_TARGET_DIR", ws.join("target"))
            .env("RUSTC_WRAPPER", &wrapper)
            .env_remove("RUSTC_WORKSPACE_WRAPPER")
            .env("SACE_TEST_WRAPLOG", &log)
            .output()
            .unwrap();
        let stdout = String::from_utf8_lossy(&out.stdout).to_string();
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let mut units = Vec::new();
        let mut records: Vec<PathBuf> = fs::read_dir(&log)
            .unwrap()
            .flatten()
            .map(|e| e.path())
            .collect();
        records.sort();
        for rec in records {
            let line = fs::read_to_string(rec).unwrap();
            let mut parts: Vec<String> = line
                .split('\u{1f}')
                .filter(|a| !a.is_empty())
                .map(String::from)
                .collect();
            let rustc = parts.remove(0);
            let inv = Invocation {
                rustc,
                args: parts,
                cwd: ws.to_string_lossy().to_string(),
                env: std::env::var("PATH")
                    .map(|p| BTreeMap::from([("PATH".to_string(), p)]))
                    .unwrap_or_default(),
            };
            if inv.is_primary_unit() && !units.contains(&inv) {
                units.push(inv);
            }
        }
        let arts = dependency_artifacts(&stdout, ws);
        (topo_sort(units).unwrap(), arts, stdout)
    }

    #[cfg(unix)]
    #[test]
    fn replay_loads_fresh_transitive_workspace_metadata() {
        let ws = std::env::temp_dir().join(format!("sace_rs_chain_{}", std::process::id()));
        let _ = fs::remove_dir_all(&ws);
        write(
            &ws,
            "Cargo.toml",
            "[workspace]\nmembers = [\"leaf\", \"middle\", \"app\"]\nresolver = \"2\"\n",
        );
        for (name, dependency, source) in [
            ("leaf", "", "pub struct Number(pub u32);\n"),
            (
                "middle",
                "[dependencies]\nleaf = { path = \"../leaf\" }\n",
                "pub fn number() -> leaf::Number { leaf::Number(1) }\n",
            ),
            (
                "app",
                "[dependencies]\nmiddle = { path = \"../middle\" }\n",
                "pub fn value() -> u32 { middle::number().0 }\n",
            ),
        ] {
            write(
                &ws,
                &format!("{name}/Cargo.toml"),
                &format!(
                    "[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2021\"\n{dependency}"
                ),
            );
            write(&ws, &format!("{name}/src/lib.rs"), source);
        }

        let (units, artifacts, _) = capture(&ws);
        assert_eq!(units.len(), 3);
        replay_safe(&units, &artifacts).unwrap();
        write(
            &ws,
            "leaf/src/lib.rs",
            "pub struct Number(pub u32);\npub fn added() {}\n",
        );

        let out_dir = ws.join("direct-out");
        write(&out_dir, "libstale.rmeta", "artifact from a prior replay");
        let messages = run_direct(&units, &out_dir).unwrap();
        assert!(
            messages.iter().all(|message| message["level"] != "error"),
            "{messages:?}"
        );
        assert!(!out_dir.join("libstale.rmeta").exists());
        let _ = fs::remove_dir_all(&ws);
    }

    /// Real toolchain: a workspace whose primary proc-macro is untouched replays the crate that
    /// uses it directly (its `.dylib` pinned), and editing the proc-macro moves the fingerprint.
    #[cfg(unix)]
    #[test]
    fn untouched_proc_macro_allows_direct_replay_and_editing_it_forces_a_recapture() {
        let ws = std::env::temp_dir().join(format!("sace_rs_pm_{}", std::process::id()));
        let _ = fs::remove_dir_all(&ws);
        write(
            &ws,
            "Cargo.toml",
            "[workspace]\nmembers = [\"mac\", \"user\"]\nresolver = \"2\"\n",
        );
        write(
            &ws,
            "mac/Cargo.toml",
            "[package]\nname = \"mac\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[lib]\nproc-macro = true\n",
        );
        write(
            &ws,
            "mac/src/lib.rs",
            "mod helper;\nuse proc_macro::TokenStream;\n\n#[proc_macro]\npub fn answer(_i: TokenStream) -> TokenStream {\n    helper::value().parse().unwrap()\n}\n",
        );
        write(
            &ws,
            "mac/src/helper.rs",
            "pub fn value() -> &'static str {\n    \"42u32\"\n}\n",
        );
        write(
            &ws,
            "user/Cargo.toml",
            "[package]\nname = \"user\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\nmac = { path = \"../mac\" }\n",
        );
        write(
            &ws,
            "user/src/lib.rs",
            "pub fn f() -> u32 {\n    mac::answer!()\n}\n",
        );

        let (units, arts, stdout) = capture(&ws);
        assert!(!capture_incomplete(&stdout, &ws));
        assert!(
            units.iter().any(Invocation::is_pinned_proc_macro),
            "{units:#?}"
        );
        replay_safe(&units, &arts).expect("an untouched proc-macro no longer blocks replay");
        let fp0 = fingerprint(&ws, &units, &arts);
        let out_dir = ws.join("direct-out");

        // Edits to the crate that USES the macro: same fingerprint, real rustc verdicts.
        write(
            &ws,
            "user/src/lib.rs",
            "pub fn f() -> bool {\n    mac::answer!()\n}\n",
        );
        assert_eq!(fp0, fingerprint(&ws, &units, &arts));
        let msgs = run_direct(&units, &out_dir).unwrap();
        assert!(
            msgs.iter().any(|m| m["code"]["code"] == "E0308"),
            "type error through the pinned macro: {msgs:#?}"
        );
        write(
            &ws,
            "user/src/lib.rs",
            "pub fn f() -> u32 {\n    mac::answer!() + 1\n}\n",
        );
        let msgs = run_direct(&units, &out_dir).unwrap();
        assert!(
            !msgs
                .iter()
                .any(|m| m["level"].as_str().is_some_and(|l| l.starts_with("error"))),
            "{msgs:#?}"
        );

        // Editing the proc-macro crate (any file its dep-info lists) forces a re-capture.
        write(
            &ws,
            "mac/src/helper.rs",
            "pub fn value() -> &'static str {\n    \"true\"\n}\n",
        );
        assert_ne!(fp0, fingerprint(&ws, &units, &arts));
        let _ = fs::remove_dir_all(&ws);
    }
}

#[cfg(test)]
#[test]
fn windows_artifact_paths_match_captured_externs_on_every_host() {
    let producer = Invocation {
        rustc: String::new(),
        cwd: String::new(),
        args: [
            "--crate-name",
            "dep",
            "--out-dir",
            r"C:\target\deps",
            "src/lib.rs",
        ]
        .map(String::from)
        .into(),
        env: BTreeMap::new(),
    };
    let mut consumer = producer.clone();
    consumer.args[1] = "app".into();
    consumer
        .args
        .extend(["--extern".into(), r"dep=C:\target\deps\libdep.rmeta".into()]);
    let order = topo_sort(vec![consumer.clone(), producer.clone()]).unwrap();
    assert_eq!(order, [producer, consumer.clone()]);
    assert!(replay_safe(&order, &BTreeSet::new()).is_ok());
    let remap = BTreeMap::from([(
        "C:/target/deps/libdep.rmeta".into(),
        "direct/libdep.rmeta".into(),
    )]);
    assert!(
        consumer
            .direct_args(Path::new("direct"), &remap)
            .contains(&"dep=direct/libdep.rmeta".into())
    );
}

// The capture format stores Unicode strings. Fall back to Cargo when the inherited
// environment cannot be replayed exactly.
fn captured_env(
    vars: impl IntoIterator<Item = (OsString, OsString)>,
) -> Option<BTreeMap<String, String>> {
    vars.into_iter()
        .filter(|(key, _)| !key.to_str().is_some_and(|key| STRIPPED_ENV.contains(&key)))
        .map(|(key, value)| Some((key.into_string().ok()?, value.into_string().ok()?)))
        .collect()
}
