//! The ONE declarative catalog of the language adapters SACE knows by name (#248, #200).
//!
//! Every host that needs to know something about a language adapter reads it from
//! [`CATALOG`] instead of keeping its own list:
//!
//! - `sace-server init` / `up` adapter detection (which built-ins and packaged sidecars a
//!   checkout needs, from its file extensions and project markers),
//! - `--adapter <lang>=builtin` validation (`sace-server` adapter specs and live promotion),
//! - adapter wiring in `sace-server`'s registry and the standalone `sace-mcp` binary (how an
//!   in-process adapter is constructed, a sidecar's [`SoundnessMode`], whether compiler-pool
//!   workers share one sidecar, and which auxiliary manifests a sidecar must see).
//!
//! The catalog is pure data: it names no host paths and starts nothing. In-process adapters
//! the `sace-mcp` crate can build itself are [`Wiring::Router`] constructors; the ones that need
//! a host's context (repo root, `sace.toml` layout, the router they wrap) are enumerated
//! [`Wiring`] variants every host dispatches on exhaustively.

use SoundnessMode::{DynamicPartial, StaticSound};
use sace_engine::{LanguageAdapter, SoundnessMode};

/// The adapter command of an in-process adapter: `<lang>=builtin`.
pub const BUILTIN_COMMAND: &str = "builtin";

/// How a host constructs an in-process (`<lang>=builtin`) adapter.
#[derive(Debug, Clone, Copy)]
pub enum Wiring {
    /// A self-contained adapter registered as an ordinary router route.
    Router(fn() -> Box<dyn LanguageAdapter>),
    /// `sace-adapter-ts` (`TsAdapter`, rooted at the repo, with the `sace.toml` project).
    TypeScript,
    /// `sace-adapter-py` (`PyAdapter`).
    Python,
    /// `sace-adapter-rs` (`RustAdapter`, rooted at the repo, with a private Cargo scratch /
    /// target pair per router slot: guard, fast lane and every compiler-pool worker).
    Rust,
    /// `sace-adapter-sfc`: one route per dialect (`vue`, `svelte`, `astro`) not configured
    /// explicitly.
    Sfc,
    /// `sace-adapter-md`: a `MarkdownOverlay` wrapping every other route.
    MarkdownOverlay,
    /// `sace-adapter-text`: the router's lossless FALLBACK route (`text=builtin[:<patterns>]`).
    TextFallback,
}

impl Wiring {
    /// Whether the plain `<lang>=builtin` spec selects this adapter. The text fallback is
    /// configured by its pattern form (`text=builtin:<pattern>,...`, e.g. `text=builtin:**`),
    /// which spec parsers treat as an ordinary command.
    pub fn accepts_plain_builtin(self) -> bool {
        !matches!(self, Self::TextFallback)
    }
}

/// When `sace-server init` / `up` enable an adapter for a checkout.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Detection {
    /// Always (cheap in-process adapters that select their own files).
    Always,
    /// When a tracked file has one of the spec's [`BuiltinAdapterSpec::extensions`].
    OnExtensions,
    /// Never automatically: only an explicit `--adapter` registers it.
    Explicit,
}

/// How detection launches a packaged sidecar found in `$SACE_HOME/bin` or on `PATH`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SidecarLauncher {
    /// The sidecar executable (`EXE_SUFFIX` is appended on lookup).
    pub executable: &'static str,
    /// `(runtime, script)` fallback when no executable is installed: run `script` (from
    /// `$SACE_HOME/bin`) with `runtime` (e.g. `node sace-adapter-quint.js`).
    pub script: Option<(&'static str, &'static str)>,
}

/// One language adapter SACE knows by name.
#[derive(Debug, Clone, Copy)]
pub struct BuiltinAdapterSpec {
    /// The router language (`--adapter <language>=...`).
    pub language: &'static str,
    /// File extensions (without the dot) that make detection enable this adapter.
    pub extensions: &'static [&'static str],
    /// When detection enables it.
    pub detection: Detection,
    /// The in-process implementation, when there is one (`<language>=builtin`).
    pub builtin: Option<Wiring>,
    /// The packaged sidecar detection registers, when there is one.
    pub sidecar: Option<SidecarLauncher>,
    /// Soundness of a stdio sidecar serving this language.
    pub soundness: SoundnessMode,
    /// Lightweight sidecar: compiler-pool workers share the guard slot's process instead of
    /// spawning one each (no per-worker compiler state worth isolating).
    pub shared_across_workers: bool,
    /// Repo-relative non-source files a sidecar must see next to the sources it imports
    /// (manifests, toolchain pins).
    pub auxiliary_files: &'static [&'static str],
    /// File names that mark a project root of this language (reported by detection).
    pub project_markers: &'static [&'static str],
}

impl BuiltinAdapterSpec {
    /// Whether `<language>=builtin` selects this spec's in-process adapter.
    pub fn accepts_plain_builtin(&self) -> bool {
        self.builtin.is_some_and(Wiring::accepts_plain_builtin)
    }

    /// The adapter command detection registers for an in-process adapter (`builtin`, or the
    /// text fallback's catch-all `builtin:**`).
    pub fn builtin_command(&self) -> Option<&'static str> {
        self.builtin.map(|wiring| match wiring {
            Wiring::TextFallback => sace_adapter_text::CATCH_ALL_BUILTIN,
            _ => BUILTIN_COMMAND,
        })
    }

    /// Whether detection enables this adapter for a checkout holding a file with extension
    /// `extension`.
    pub fn claims_extension(&self, extension: &str) -> bool {
        self.detection == Detection::OnExtensions && self.extensions.contains(&extension)
    }
}

/// A sidecar-only language that only an explicit `--adapter` registers.
const fn sidecar(
    language: &'static str,
    soundness: SoundnessMode,
    shared_across_workers: bool,
) -> BuiltinAdapterSpec {
    BuiltinAdapterSpec {
        language,
        extensions: &[],
        detection: Detection::Explicit,
        builtin: None,
        sidecar: None,
        soundness,
        shared_across_workers,
        auxiliary_files: &[],
        project_markers: &[],
    }
}

/// A self-contained in-process adapter detection always enables.
const fn always_builtin(
    language: &'static str,
    builtin: Wiring,
    soundness: SoundnessMode,
) -> BuiltinAdapterSpec {
    BuiltinAdapterSpec {
        language,
        extensions: &[],
        detection: Detection::Always,
        builtin: Some(builtin),
        sidecar: None,
        soundness,
        shared_across_workers: false,
        auxiliary_files: &[],
        project_markers: &[],
    }
}

fn css() -> Box<dyn LanguageAdapter> {
    Box::new(sace_adapter_css::CssAdapter::new())
}

fn html() -> Box<dyn LanguageAdapter> {
    Box::new(sace_adapter_html::HtmlAdapter::new())
}

fn config() -> Box<dyn LanguageAdapter> {
    Box::new(sace_adapter_config::ConfigAdapter::new())
}

fn sql() -> Box<dyn LanguageAdapter> {
    Box::new(sace_adapter_sql::SqlAdapter::new())
}

fn hcl() -> Box<dyn LanguageAdapter> {
    Box::new(sace_adapter_hcl::HclAdapter::new())
}

/// Every language adapter SACE knows by name, in detection order (built-ins first, then the
/// packaged sidecars). A language missing here is a user-supplied sidecar: [`StaticSound`],
/// one process per worker, no auxiliary files.
pub const CATALOG: &[BuiltinAdapterSpec] = &[
    always_builtin("markdown", Wiring::MarkdownOverlay, DynamicPartial),
    always_builtin("html", Wiring::Router(html), DynamicPartial),
    always_builtin("css", Wiring::Router(css), DynamicPartial),
    always_builtin("config", Wiring::Router(config), DynamicPartial),
    always_builtin("sql", Wiring::Router(sql), DynamicPartial),
    always_builtin("hcl", Wiring::Router(hcl), DynamicPartial),
    always_builtin("text", Wiring::TextFallback, StaticSound),
    BuiltinAdapterSpec {
        language: "typescript",
        extensions: &["ts", "tsx", "mts", "cts", "js", "jsx", "mjs", "cjs"],
        detection: Detection::OnExtensions,
        builtin: Some(Wiring::TypeScript),
        sidecar: None,
        soundness: StaticSound,
        shared_across_workers: false,
        auxiliary_files: &[],
        project_markers: &["package.json", "tsconfig.json"],
    },
    BuiltinAdapterSpec {
        language: "sfc",
        extensions: &["vue", "svelte", "astro"],
        detection: Detection::OnExtensions,
        builtin: Some(Wiring::Sfc),
        sidecar: None,
        soundness: StaticSound,
        shared_across_workers: true,
        auxiliary_files: &[],
        project_markers: &[],
    },
    BuiltinAdapterSpec {
        language: "python",
        extensions: &["py", "pyi"],
        detection: Detection::OnExtensions,
        builtin: Some(Wiring::Python),
        sidecar: None,
        soundness: DynamicPartial,
        shared_across_workers: true,
        auxiliary_files: &[],
        project_markers: &["pyproject.toml"],
    },
    BuiltinAdapterSpec {
        language: "lean",
        extensions: &["lean"],
        detection: Detection::OnExtensions,
        builtin: None,
        sidecar: Some(SidecarLauncher {
            executable: "sace-adapter-lean",
            script: None,
        }),
        soundness: DynamicPartial,
        shared_across_workers: false,
        auxiliary_files: &[],
        project_markers: &["lakefile.lean"],
    },
    BuiltinAdapterSpec {
        language: "quint",
        extensions: &["qnt"],
        detection: Detection::OnExtensions,
        builtin: None,
        sidecar: Some(SidecarLauncher {
            executable: "sace-adapter-quint",
            script: Some(("node", "sace-adapter-quint.js")),
        }),
        soundness: StaticSound,
        shared_across_workers: true,
        auxiliary_files: &[],
        project_markers: &[],
    },
    BuiltinAdapterSpec {
        language: "rust",
        extensions: &["rs"],
        detection: Detection::OnExtensions,
        // In process by default (#281); `rust=<sace-adapter-rs path>` still runs the packaged
        // stdio sidecar.
        builtin: Some(Wiring::Rust),
        sidecar: Some(SidecarLauncher {
            executable: "sace-adapter-rs",
            script: None,
        }),
        soundness: StaticSound,
        shared_across_workers: false,
        auxiliary_files: &[
            "Cargo.toml",
            "Cargo.lock",
            "rust-toolchain",
            "rust-toolchain.toml",
            ".cargo/config",
            ".cargo/config.toml",
        ],
        project_markers: &["Cargo.toml"],
    },
    sidecar("javascript", DynamicPartial, true),
    sidecar("ruby", DynamicPartial, true),
    sidecar("php", DynamicPartial, true),
    sidecar("vue", DynamicPartial, true),
    sidecar("svelte", DynamicPartial, true),
    sidecar("astro", DynamicPartial, true),
    sidecar("go", StaticSound, false),
    sidecar("swift", StaticSound, false),
];

/// The catalog entry of `language`.
pub fn spec(language: &str) -> Option<&'static BuiltinAdapterSpec> {
    CATALOG.iter().find(|spec| spec.language == language)
}

/// The in-process wiring `<language>=builtin` selects, if any.
pub fn builtin_wiring(language: &str) -> Option<Wiring> {
    spec(language)
        .filter(|spec| spec.accepts_plain_builtin())
        .and_then(|spec| spec.builtin)
}

/// Languages `<language>=builtin` accepts, in catalog order.
pub fn builtin_languages() -> impl Iterator<Item = &'static str> {
    CATALOG
        .iter()
        .filter(|spec| spec.accepts_plain_builtin())
        .map(|spec| spec.language)
}

/// `builtin_languages` joined for error messages (`markdown, html, ...`).
pub fn builtin_languages_list() -> String {
    builtin_languages().collect::<Vec<_>>().join(", ")
}

/// Soundness of a stdio sidecar serving `language` ([`StaticSound`] when unknown).
pub fn soundness(language: &str) -> SoundnessMode {
    spec(language).map_or(StaticSound, |spec| spec.soundness)
}

/// Whether compiler-pool workers share one `language` sidecar (lightweight adapters).
pub fn shared_across_workers(language: &str) -> bool {
    spec(language).is_some_and(|spec| spec.shared_across_workers)
}

/// Auxiliary files a `language` sidecar must see (none when unknown).
pub fn auxiliary_files(language: &str) -> &'static [&'static str] {
    spec(language).map_or(&[], |spec| spec.auxiliary_files)
}

/// Whether `file_name` marks a project root of any cataloged language.
pub fn is_project_marker(file_name: &str) -> bool {
    CATALOG
        .iter()
        .any(|spec| spec.project_markers.contains(&file_name))
}
