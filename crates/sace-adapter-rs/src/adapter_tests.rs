//! The in-process [`RustAdapter`] (#281): its AST side (parse, analyse, import, project, move
//! planning) never waits for the `cargo check` side, and every slot keeps its own dirs.

use crate::{LANGUAGE, RustAdapter, lock};
use sace_engine::{ContainerMoveRequest, LanguageAdapter, SoundnessMode};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::mpsc;
use std::time::Duration;

/// An AST call that must not wait for a held check lock finishes well within this bound.
const PROMPT: Duration = Duration::from_secs(20);

fn fixture(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("sace_rs_adapter_{name}_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    for (path, text) in [
        (
            "Cargo.toml",
            "[package]\nname = \"demo\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
        ),
        (
            "src/lib.rs",
            "pub mod bar;\n\npub fn top() -> u32 {\n    bar::f()\n}\n",
        ),
        ("src/bar.rs", "pub fn f() -> u32 {\n    1\n}\n"),
    ] {
        let file = dir.join(path);
        fs::create_dir_all(file.parent().unwrap()).unwrap();
        fs::write(file, text).unwrap();
    }
    dir
}

fn repo(dir: &Path) -> String {
    dir.to_string_lossy().into_owned()
}

/// #281: while one call holds the check side (a long `cargo check`), parsing, importing,
/// analysing, projecting and move planning on the same adapter all still complete.
#[test]
fn ast_operations_never_wait_for_the_check_lock() {
    let dir = fixture("ast_unblocked");
    let adapter = RustAdapter::new(Some(&dir), None, None);
    assert_eq!(adapter.language(), LANGUAGE);
    assert_eq!(adapter.soundness_mode(), SoundnessMode::StaticSound);

    std::thread::scope(|scope| {
        let check = lock(&adapter.check);
        let (done, finished) = mpsc::channel();
        let adapter = &adapter;
        let root = repo(&dir);
        scope.spawn(move || {
            let parsed = adapter.parse_symbol("pub fn g(x: u32) -> u32 { x }");
            let snapshot = adapter.import_repo(&root);
            let outcome = parsed.and_then(|parsed| {
                let snapshot = snapshot?;
                let top = snapshot
                    .symbols
                    .values()
                    .find(|sv| sv.display_name == "top")
                    .ok_or("no `top`")?;
                let (refs, _contract) = adapter.analyze_symbol(&snapshot, top)?;
                let projected = adapter.project_container(&snapshot, &top.container_id)?;
                let plan = adapter.plan_move_containers(
                    &snapshot,
                    &[ContainerMoveRequest {
                        from_path: "src/bar.rs".into(),
                        to_path: "src/baz.rs".into(),
                    }],
                )?;
                Ok((parsed.display_name, refs.len(), projected.files.len(), plan))
            });
            let _ = done.send(outcome);
        });
        let outcome = finished
            .recv_timeout(PROMPT)
            .expect("an AST call waited for the held check lock");
        drop(check);
        let (name, refs, files, plan) = outcome.expect("AST operations succeed");
        assert_eq!(name.as_deref(), Some("g"));
        assert!(refs >= 1, "`top` calls `bar::f`");
        assert_eq!(files, 1);
        assert_eq!(plan.container_renames.len(), 1);
        assert!(
            plan.file_rewrites
                .iter()
                .any(|rewrite| rewrite.path == "src/lib.rs"),
            "{plan:?}"
        );
    });
    let _ = fs::remove_dir_all(&dir);
}

/// Each registry slot passes its own scratch and target dirs: the check side uses them, made
/// absolute, instead of the process-wide defaults.
#[test]
fn per_slot_scratch_and_target_dirs_are_kept_absolute() {
    let dir = fixture("slot_dirs");
    let adapter = RustAdapter::new(
        Some(&dir),
        Some(PathBuf::from("slot-scratch")),
        Some(dir.join("slot-target")),
    );
    let check = lock(&adapter.check);
    let scratch = check.scratch_dir.clone().expect("the slot's scratch dir");
    assert!(scratch.is_absolute(), "{}", scratch.display());
    assert!(scratch.ends_with("slot-scratch"), "{}", scratch.display());
    assert_eq!(
        check.target_dir.as_deref(),
        Some(dir.join("slot-target").as_path())
    );
    drop(check);
    let _ = fs::remove_dir_all(&dir);
}
