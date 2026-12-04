//! `import_repo` / `import_files`: walk `.rs` files, extract symbols, resolve refs, hash.

use crate::extract::{extract_file, sanitize, surface_for};
use crate::model::{Container, Contract, Snapshot, SymbolVersion, sha256_hex};
use crate::resolve::CrateIndex;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

pub const LANGUAGE: &str = "rust";

/// Directory names skipped when they are NOT known to git: build output and vendored trees.
/// `target` is only skipped when it really is Cargo build output ([`is_build_output_dir`]), so a
/// source module directory such as `src/input/target/` is still imported.
const DEFAULT_SKIP_DIRS: &[&str] = &[
    "target",
    "node_modules",
    "dist",
    "cdk.out",
    "coverage",
    "__pycache__",
];

/// `SACE_EXCLUDE`: comma-separated directory names the user excludes everywhere, tracked or not.
fn user_excluded_dirs() -> BTreeSet<String> {
    std::env::var("SACE_EXCLUDE")
        .unwrap_or_default()
        .split(',')
        .map(str::trim)
        .filter(|e| !e.is_empty())
        .map(String::from)
        .collect()
}

/// Is `dir` (a directory named `target`, or any directory) Cargo build output rather than source?
/// Cargo writes `CACHEDIR.TAG` and `.rustc_info.json` into every target dir it creates; `debug/`
/// / `release/` profiles and a sibling `Cargo.toml` identify older or partial ones.
pub fn is_build_output_dir(dir: &Path) -> bool {
    dir.join("CACHEDIR.TAG").is_file()
        || dir.join(".rustc_info.json").is_file()
        || dir.join("debug").is_dir()
        || dir.join("release").is_dir()
        || dir.parent().is_some_and(|p| p.join("Cargo.toml").is_file())
}

/// Should a directory found by a filesystem walk (no git information) be skipped? Dot-dirs,
/// `SACE_EXCLUDE`, the default skip names, and `target` only when it is build output.
pub fn skip_walked_dir(dir: &Path, name: &str, user: &BTreeSet<String>) -> bool {
    if name.starts_with('.') || user.contains(name) {
        return true;
    }
    if name == "target" {
        return is_build_output_dir(dir);
    }
    DEFAULT_SKIP_DIRS.contains(&name)
}

/// `SACE_RESPECT_GITIGNORE` (default ON; `0` / `false` / `no` / `off` disable it).
fn respect_gitignore() -> bool {
    !matches!(
        std::env::var("SACE_RESPECT_GITIGNORE")
            .unwrap_or_default()
            .trim()
            .to_ascii_lowercase()
            .as_str(),
        "0" | "false" | "no" | "off"
    )
}

/// What git knows under `root`, as `root`-relative `/` paths.
#[derive(Debug, Default)]
pub struct GitFiles {
    /// `git ls-files --cached`: tracked (including tracked files a `.gitignore` re-includes or
    /// that were force-added under an ignored directory such as `**/target/`). May list files
    /// deleted from the working tree.
    pub tracked: BTreeSet<String>,
    /// `git ls-files --others --exclude-standard`: untracked and not ignored.
    pub untracked: BTreeSet<String>,
}

/// [`GitFiles`] of `root`, or `None` when `root` is not in a git worktree, git fails, gitignore
/// support is off, or git lists nothing (e.g. `root` itself is ignored by an enclosing repo).
pub fn git_files(root: &Path) -> Option<GitFiles> {
    if !respect_gitignore() {
        return None;
    }
    let ls = |args: &[&str]| {
        sace_host::git_ls_files(root, args, sace_host::DEFAULT_GIT_TIMEOUT).map(|l| l.paths)
    };
    let tracked = ls(&["--cached"])?;
    let untracked = ls(&["--others", "--exclude-standard"])?;
    if tracked.is_empty() && untracked.is_empty() {
        return None;
    }
    Some(GitFiles { tracked, untracked })
}

/// Should an UNTRACKED (but not ignored) `rel` path be skipped by the default name rules? Git
/// has not ignored it, but a repo without a `target/` ignore rule would otherwise flood us with
/// build output.
pub fn untracked_in_skipped_dir(root: &Path, rel: &str) -> bool {
    let parts: Vec<&str> = rel.split('/').collect();
    let Some((_, dirs)) = parts.split_last() else {
        return true;
    };
    let mut cur = root.to_path_buf();
    for d in dirs {
        cur.push(d);
        if *d == "target" {
            if is_build_output_dir(&cur) {
                return true;
            }
        } else if DEFAULT_SKIP_DIRS.contains(d) {
            return true;
        }
    }
    false
}

/// Sorted repo-relative (`/`-separated) paths of every `.rs` file under `root`.
///
/// Inside a git worktree the list comes from git, which has already applied every `.gitignore`
/// (including `!…/target/…` re-includes): tracked files are always kept (only dot-dirs and
/// `SACE_EXCLUDE` apply), untracked-but-not-ignored files additionally skip the default build /
/// vendor directories. Outside git, a recursive walk skips dot-dirs, `SACE_EXCLUDE`, the default
/// names, and `target/` directories that are Cargo build output.
pub fn walk_rs_files(root: &Path) -> Result<Vec<String>, String> {
    let user = user_excluded_dirs();
    if let Some(git) = git_files(root) {
        let safe = sace_host::WorkspaceDiscovery::new(root);
        let keep = |rel: &String, tracked: bool| {
            let parts: Vec<&str> = rel.split('/').collect();
            let Some((file, dirs)) = parts.split_last() else {
                return false;
            };
            file.ends_with(".rs")
                && !dirs.iter().any(|d| d.starts_with('.') || user.contains(*d))
                && (tracked || !untracked_in_skipped_dir(root, rel))
                // `--cached` also lists files deleted from the working tree; symlinks and files
                // inside nested repositories are refused.
                && safe.check_path(rel).is_ok()
        };
        let mut out: BTreeSet<String> = git
            .tracked
            .iter()
            .filter(|rel| keep(rel, true))
            .cloned()
            .collect();
        out.extend(git.untracked.iter().filter(|rel| keep(rel, false)).cloned());
        return Ok(out.into_iter().collect());
    }
    sace_host::WorkspaceDiscovery::new(root)
        .select(|rel| rel.ends_with(".rs"))
        .git(false)
        .root_gitignore(false)
        .skip_dir_if(|dir, rel| skip_walked_dir(dir, rel.rsplit('/').next().unwrap_or(rel), &user))
        .discover()
        .map(|listing| listing.paths)
}

fn unique_id(taken: &mut BTreeSet<String>, candidates: &[String], salt: &str) -> String {
    for c in candidates {
        if taken.insert(c.clone()) {
            return c.clone();
        }
    }
    let mut n = 0u32;
    loop {
        let c = format!(
            "{}_{}",
            candidates[0],
            &sha256_hex(format!("{salt}#{n}").as_bytes())[..8]
        );
        if taken.insert(c.clone()) {
            return c;
        }
        n += 1;
    }
}

/// Build a full snapshot from in-memory `(path_meta, source)` files.
#[cfg(test)]
pub fn build_snapshot(files: &[(String, String)]) -> Snapshot {
    build_snapshot_in(files, None)
}

pub fn read_files(root: &Path, rels: &[String]) -> Result<Vec<(String, String)>, String> {
    rels.iter()
        .map(|rel| {
            let p = root.join(rel);
            let bytes = fs::read(&p).map_err(|e| format!("read {}: {e}", p.display()))?;
            let src = String::from_utf8(bytes).map_err(|_| format!("{rel}: not valid UTF-8"))?;
            Ok((rel.clone(), src))
        })
        .collect()
}

pub fn import_repo(root: &Path) -> Result<Snapshot, String> {
    let rels = walk_rs_files(root)?;
    Ok(build_snapshot_in(&read_files(root, &rels)?, Some(root)))
}

/// Incremental import for `sync_from_git`: ids are identical to a full import because they are
/// derived from paths and names only; refs resolve against the whole crate on disk.
pub fn import_files(root: &Path, wanted: &[String]) -> Result<Snapshot, String> {
    let full = import_repo(root)?;
    let wanted: BTreeSet<String> = wanted
        .iter()
        .map(|p| p.trim_start_matches("./").replace('\\', "/"))
        .collect();
    let containers: BTreeMap<_, _> = full
        .containers
        .into_iter()
        .filter(|(_, c)| wanted.contains(&c.path_meta))
        .collect();
    let symbols = full
        .symbols
        .into_iter()
        .filter(|(_, s)| containers.contains_key(&s.container_id))
        .collect();
    let mut snap = Snapshot {
        snapshot_id: String::new(),
        symbols,
        containers,
    };
    snap.compute_id();
    Ok(snap)
}

/// Split an `impl` into its own text and one child symbol per associated item.
///
/// The parent body keeps only its own source: every child's byte range is cut out and nothing is
/// left in its place. Each child's `order_rank` is its structural slot
/// ([`sace_host::cut_children`]): which gap between the impl's own items it sat in (counted from
/// the closing brace), its line distance to the end of that gap and its column, so projection
/// puts it back byte-exactly. An impl whose children cannot be encoded stays ONE symbol.
fn impl_children(parent: &mut SymbolVersion, taken: &mut BTreeSet<String>) -> Vec<SymbolVersion> {
    let extracted = crate::extract::extract_impl_members(&parent.body);
    if extracted.is_empty() {
        return Vec::new();
    }
    let Some(layout) = crate::extract::impl_member_layout(&parent.body) else {
        return Vec::new();
    };
    let ranges: Vec<_> = extracted
        .iter()
        .map(|member| member.range.clone())
        .collect();
    let Some(cut) = sace_host::cut_children(&parent.body, &layout, &ranges) else {
        return Vec::new();
    };
    let mut names = BTreeMap::new();
    let mut children = Vec::with_capacity(extracted.len());
    for (member, rank) in extracted.into_iter().zip(cut.ranks) {
        let info = member.info;
        let count = names
            .entry((info.namespace, info.name.clone()))
            .or_insert(0);
        let name = if *count == 0 {
            info.name
        } else {
            format!("{}#{}", info.name, count)
        };
        *count += 1;
        let slug = sanitize(&name.replace('#', "_"));
        let id = unique_id(
            taken,
            &[
                format!("{}__{slug}", parent.symbol_id),
                format!("{}__{}_{slug}", parent.symbol_id, info.namespace),
            ],
            &format!("{}:{}:{name}", parent.symbol_id, info.namespace),
        );
        let mut child = parent.clone();
        child.symbol_id = id;
        child.parent_id = Some(parent.symbol_id.clone());
        child.kind = info.kind.into();
        child.namespace = info.namespace.into();
        child.display_name = name;
        child.visibility = info.visibility;
        child.body = parent.body[member.range].to_string();
        child.doc = member.doc;
        child.contract = Contract::new(LANGUAGE, &member.surface);
        child.order_rank = rank;
        children.push(child);
    }
    parent.body = cut.reduced;
    parent.contract = Contract::new(LANGUAGE, &surface_for(&parent.body));
    children
}

/// [`build_snapshot`] with the import root, whose `Cargo.toml`s name the library crates that
/// integration tests, examples, benches and binaries refer to (see `CrateIndex::build_in`).
/// `parse_in_memory`: exactly the snapshot [`import_files`] yields for a checkout holding ONLY
/// `rel` with `src` (the scratch root `write_file` would otherwise materialize), without touching
/// the filesystem. Such a checkout has no `Cargo.toml` workspace and no git, so refs resolve
/// within the file ([`build_snapshot_in`] with no root) and the non-git walk filters apply: a
/// non-`.rs` path, or one under a dot-dir, a `SACE_EXCLUDE` dir or a default skip dir, imports
/// nothing (a lone scratch `target/` is not Cargo build output, so it is still imported).
pub fn parse_in_memory(rel: &str, src: &str) -> Snapshot {
    let rel = rel.trim_start_matches("./").replace('\\', "/");
    let user = user_excluded_dirs();
    let parts: Vec<&str> = rel.split('/').collect();
    let walked = parts.split_last().is_some_and(|(file, dirs)| {
        file.ends_with(".rs")
            && !dirs.iter().any(|d| {
                d.is_empty()
                    || d.starts_with('.')
                    || user.contains(*d)
                    || (*d != "target" && DEFAULT_SKIP_DIRS.contains(d))
            })
    });
    if !walked {
        let mut empty = Snapshot {
            snapshot_id: String::new(),
            symbols: BTreeMap::new(),
            containers: BTreeMap::new(),
        };
        empty.compute_id();
        return empty;
    }
    build_snapshot_in(&[(rel, src.to_string())], None)
}

pub fn build_snapshot_in(files: &[(String, String)], root: Option<&Path>) -> Snapshot {
    let mut symbols = BTreeMap::new();
    let mut containers = BTreeMap::new();
    let mut taken_ctr = BTreeSet::new();
    let mut taken_sym = BTreeSet::new();

    for (rel, src) in files {
        let raw = extract_file(src);
        if let Some(err) = &raw.parse_error {
            eprintln!(
                "[sace-adapter-rs] {rel}: not parseable by syn ({err}); imported as one verbatim symbol"
            );
        }
        let stem = rel.strip_suffix(".rs").unwrap_or(rel);
        let fslug = sanitize(stem);
        let cid = unique_id(&mut taken_ctr, &[format!("ctr_{fslug}")], rel);
        let mut name_counts: BTreeMap<(String, String), usize> = BTreeMap::new();
        let mut members = Vec::new();
        let mut ordering_sensitive = false;
        for it in &raw.items {
            let n = name_counts
                .entry((it.namespace.clone(), it.name.clone()))
                .or_insert(0);
            let display = if *n == 0 {
                it.name.clone()
            } else {
                format!("{}#{}", it.name, n)
            };
            *n += 1;
            let dslug = sanitize(&display.replace('#', "_"));
            let sid = unique_id(
                &mut taken_sym,
                &[
                    format!("sym_{fslug}__{dslug}"),
                    format!("sym_{fslug}__{}_{dslug}", it.namespace),
                ],
                &format!("{rel}:{}:{display}", it.namespace),
            );
            if it.kind == "macro" {
                ordering_sensitive = true;
            }
            let mut sv = SymbolVersion {
                symbol_id: sid.clone(),
                alive: true,
                language: LANGUAGE.into(),
                kind: it.kind.clone(),
                display_name: display,
                namespace: it.namespace.clone(),
                container_id: cid.clone(),
                parent_id: None,
                visibility: it.visibility.clone(),
                body: it.text.clone(),
                doc: it.doc.clone(),
                contract: Contract::new(LANGUAGE, &surface_for(&it.text)),
                refs: BTreeSet::new(),
                order_rank: it.order_rank,
                body_hash: String::new(),
                version_hash: String::new(),
                body_commit: String::new(),
                meta_commit: String::new(),
                last_commit: String::new(),
                sym_ver: 0,
            };
            members.push(sid.clone());
            if sv.kind == "impl" {
                for child in impl_children(&mut sv, &mut taken_sym) {
                    members.push(child.symbol_id.clone());
                    symbols.insert(child.symbol_id.clone(), child);
                }
            }
            symbols.insert(sid, sv);
        }
        let file_name = rel.rsplit('/').next().unwrap_or(rel);
        let kind = if matches!(file_name, "lib.rs" | "main.rs") {
            "crate_root"
        } else {
            "module"
        };
        containers.insert(
            cid.clone(),
            Container {
                container_id: cid,
                language: LANGUAGE.into(),
                kind: kind.into(),
                path_meta: rel.clone(),
                members,
                dep_order: Vec::new(),
                external_imports: raw.external_imports,
                ordering_sensitive,
                order_ver: 0,
                container_hash: String::new(),
            },
        );
    }

    let mut snap = Snapshot {
        snapshot_id: String::new(),
        symbols,
        containers,
    };
    let idx = CrateIndex::build_in(&snap, root);
    let refs: BTreeMap<String, _> = snap
        .symbols
        .values()
        .map(|sv| (sv.symbol_id.clone(), idx.refs_for(sv).0))
        .collect();
    for (sid, edges) in refs {
        if let Some(sv) = snap.symbols.get_mut(&sid) {
            sv.refs = edges.into_iter().collect();
            sv.rehash();
        }
    }
    let deps: BTreeMap<String, _> = snap
        .containers
        .keys()
        .map(|cid| (cid.clone(), idx.dep_order(&snap, cid)))
        .collect();
    for (cid, d) in deps {
        if let Some(c) = snap.containers.get_mut(&cid) {
            c.dep_order = d;
            c.rehash();
        }
    }
    snap.compute_id();
    snap
}

#[cfg(test)]
mod tests {
    use super::*;

    fn scratch(name: &str) -> std::path::PathBuf {
        let dir = std::env::temp_dir().join(format!("sace-rs-walk-{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    fn write(root: &Path, rel: &str, text: &str) {
        let p = root.join(rel);
        fs::create_dir_all(p.parent().unwrap()).unwrap();
        fs::write(p, text).unwrap();
    }

    /// #279: the in-memory parse is byte-identical to `import_files` over a scratch checkout
    /// holding only that file, and applies the same walk filters.
    #[test]
    fn parse_in_memory_matches_a_single_file_scratch_import() {
        let src = "use std::fmt;\n\npub struct Money(i64);\n\nimpl fmt::Display for Money {\n    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {\n        write!(f, \"{}\", self.0)\n    }\n}\n\npub fn total(a: Money) -> Money {\n    a\n}\n";
        for rel in ["src/lib.rs", "src/target/mod.rs", "crates/x/src/money.rs"] {
            let root = scratch(&format!("in-memory-{}", rel.replace('/', "_")));
            write(&root, rel, src);
            let disk = import_files(&root, &[rel.to_string()]).unwrap();
            let _ = fs::remove_dir_all(&root);
            let memory = parse_in_memory(rel, src);
            assert_eq!(memory, disk, "{rel}");
            assert_eq!(memory.containers.len(), 1, "{rel}");
        }
        for rel in ["src/lib.txt", ".hidden/lib.rs", "node_modules/x/lib.rs"] {
            let memory = parse_in_memory(rel, src);
            assert!(memory.containers.is_empty(), "{rel}");
            assert!(memory.symbols.is_empty(), "{rel}");
        }
    }

    #[test]
    fn walk_respects_gitignore_and_skips_deleted_tracked_files() {
        let root = scratch("gitignore");
        write(&root, "src/lib.rs", "pub fn a() {}\n");
        write(&root, "src/gone.rs", "pub fn g() {}\n");
        write(&root, "generated/out.rs", "pub fn gen() {}\n");
        write(&root, "src/nested/.gitignore", "local_*.rs\n");
        write(&root, "src/nested/keep.rs", "pub fn k() {}\n");
        write(&root, "src/nested/local_tmp.rs", "pub fn t() {}\n");
        write(&root, "target/debug/build.rs", "fn main() {}\n");
        write(&root, ".gitignore", "generated/\n");
        let git = |args: &[&str]| {
            sace_host::command("git")
                .arg("-C")
                .arg(&root)
                .args(args)
                .output()
                .unwrap()
        };
        if !git(&["init", "-q"]).status.success() {
            return; // git unavailable: the walk fallback is covered by every other import test
        }
        git(&["add", "src/gone.rs"]);
        fs::remove_file(root.join("src/gone.rs")).unwrap();

        assert_eq!(
            walk_rs_files(&root).unwrap(),
            vec!["src/lib.rs".to_string(), "src/nested/keep.rs".to_string()]
        );
        let _ = fs::remove_dir_all(&root);
    }

    /// Worth-style layout: `**/target/` is ignored, but tracked source lives in a module dir
    /// named `target` (force-added / re-included). Git already applied `.gitignore`, so the
    /// tracked file must be imported while real build output stays out.
    #[test]
    fn walk_keeps_tracked_source_under_target_dirs() {
        let root = scratch("tracked-target");
        write(&root, "Cargo.toml", "[package]\nname = \"x\"\n");
        write(&root, "src/lib.rs", "pub mod target;\n");
        write(&root, "src/target/mod.rs", "pub fn native_basis() {}\n");
        write(&root, "target/debug/junk.rs", "fn junk() {}\n");
        write(
            &root,
            "target/CACHEDIR.TAG",
            "Signature: 8a477f597d28d172789f06886806bc55\n",
        );
        write(&root, ".gitignore", "**/target/\n!src/target/mod.rs\n");
        let git = |args: &[&str]| {
            sace_host::command("git")
                .arg("-C")
                .arg(&root)
                .args(args)
                .output()
                .unwrap()
        };
        if !git(&["init", "-q"]).status.success() {
            return;
        }
        // A `!` rule cannot re-include a file under an ignored directory: git does not list it
        // until it is tracked, which is exactly the Worth case (`git add -f`).
        assert!(
            !walk_rs_files(&root)
                .unwrap()
                .contains(&"src/target/mod.rs".to_string())
        );
        assert!(git(&["add", "-f", "src/target/mod.rs"]).status.success());
        assert_eq!(
            walk_rs_files(&root).unwrap(),
            vec!["src/lib.rs".to_string(), "src/target/mod.rs".to_string()]
        );
        let g = git_files(&root).unwrap();
        assert!(g.tracked.contains("src/target/mod.rs"));
        assert!(!g.untracked.iter().any(|f| f.starts_with("target/")));
        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn walk_fallback_skips_only_build_output_target_dirs() {
        let root = scratch("plain-target");
        write(&root, "Cargo.toml", "[package]\nname = \"x\"\n");
        write(&root, "src/lib.rs", "pub mod target;\n");
        write(&root, "src/target/mod.rs", "pub fn native_basis() {}\n");
        write(&root, "target/debug/junk.rs", "fn junk() {}\n");
        write(
            &root,
            "sub/target/CACHEDIR.TAG",
            "Signature: 8a477f597d28d172789f06886806bc55\n",
        );
        write(&root, "sub/target/x.rs", "fn x() {}\n");
        assert_eq!(
            walk_rs_files(&root).unwrap(),
            vec!["src/lib.rs".to_string(), "src/target/mod.rs".to_string()]
        );
        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn walk_falls_back_outside_git() {
        let root = scratch("plain");
        write(&root, "a.rs", "fn a() {}\n");
        write(&root, "node_modules/x.rs", "fn x() {}\n");
        write(&root, "cdk.out/y.rs", "fn y() {}\n");
        write(&root, ".hidden/z.rs", "fn z() {}\n");
        // A dir outside any git worktree (temp dir): git ls-files fails -> recursive walk.
        assert_eq!(walk_rs_files(&root).unwrap(), vec!["a.rs".to_string()]);
        let _ = fs::remove_dir_all(&root);
    }
}
