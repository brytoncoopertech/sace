//! # `sace-engine` — pure deterministic SACE state machine
//!
//! Deterministic-by-construction engine matching the formally verified SACE v3 specification
//! (`docs/SACE-v2-spec.md`), Quint models (`models/`) and Lean 4 proofs (`proofs/`).
//!
//! Invariants (see `docs/CRATE_ARCHITECTURE.md`):
//! - zero storage-backend or language assumptions: storage plugs in via [`ObjectStore`], every
//!   language via [`LanguageAdapter`]. Enforced by the crate DAG (this crate cannot name
//!   `rusqlite`, `sace-store-sqlite`, `sace-adapter-stdio` or `sace-git`) and `deny.toml`.
//! - zero wall-clock access: time flows only through the injected [`Clock`]. Enforced by
//!   `clippy.toml` (`SystemTime::now` / `Instant::now` are disallowed methods).
//! - deterministic collections only (`BTreeMap`/`BTreeSet`). Enforced by `clippy.toml`.
//! - zero OS I/O, ambient process state and thread spawning. Enforced by this crate's own
//!   `clippy.toml` (root rules + bans on `std::fs`, `std::process`, `std::env`, `std::net`,
//!   `std::thread::spawn`).

pub use adapter::{
    Clock, CompatClass, ContainerMoveRequest, ContainerRename, DeferValidation,
    DynamicStringWarning, ExternalFileEdit, FileRewrite, InMemoryParseError, LanguageAdapter,
    LocalAnalysis, MovePlan, ParsedSymbol, RuntimePersistenceWarning, SimClock, SoundnessMode,
    SplicePolicy, SymbolAnalysis, SymbolRewrite, SyntaxError, ValidationHints, count_markers,
    visibility_is_one_of,
};
pub use commit::{
    CheckedDeltaTx, DeltaCheckSlice, Phase2DeltaOutcome, load_check_slice_delta,
    load_reanalysis_slice_delta, phase1_check_delta, phase1_check_delta_on_slice, phase2_cas_delta,
};
pub use commit::{
    CheckedTx, CommitEngine, CommitError, CommitMeta, ContainerOps, PROTECTED_REF, RebaseReport,
    TxHandle, TxId, apply_overlay, apply_overlay_full, merge_imports, reconcile_members,
    same_container_meta, validate_container_path,
};
pub use commit::{phase2_cas_delta_with_policy, reanalyze_tx_delta};
pub use cross_lang::{
    CanonicalField, CanonicalSchema, CanonicalType, ContractBinding, ContractRole,
};
pub use dag::{CommitGraph, check_commit_seq};
pub use graph_audit::{
    Completeness, ContainerTally, GraphHealth, UnresolvedCategory, UnresolvedEdge,
    UnresolvedRatchet,
};
pub use impact::{ImpactTestPlan, ImpactedTest, find_impacted_tests, find_impacted_tests_in_tx};
pub use merge::{
    FastForward, MergeConflict, MergeEngine, MergeOutcome, MergeResolution, classify_fast_forward,
};
pub use policy::PolicyContext;
pub use rename::rename_identifier_in_code;
pub use router::{PathFilter, RouterAdapter, scope_snapshot};
pub use search::{ScoredSymbol, SearchFilter};
pub use slice::{MemberIndex, PrSlice, SliceError, SlicePlan};
pub use store::{
    CommitPins, DeltaCommit, ExportProvenance, GitSyncLanding, MemoryStore, ObjectStore,
    StoreError, normalized_git_sha,
};
pub use warnings::{StaleItem, WarningCursor, WarningDelivery};

pub mod adapter;
pub mod bridges;
pub mod commit;
pub mod cross_lang;
pub mod dag;
pub mod graph_audit;
pub mod impact;
pub mod merge;
pub mod merge3;

pub mod policy;
pub mod rename;
pub mod router;
pub mod search;
pub mod slice;
pub mod store;
pub mod warnings;
