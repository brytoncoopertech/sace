//! `sace-adapter-rs`: the stdio sidecar build of SACE's Rust `LanguageAdapter`.
//!
//! A thin wrapper: every method is served by the in-process adapter crate
//! (`crates/sace-adapter-rs`), which `sace-server` also registers directly as `rust=builtin`.

fn main() {
    sace_adapter_rs::stdio_main();
}
