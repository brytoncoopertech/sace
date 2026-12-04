use std::process::ExitCode;
#[path = "../main.rs"]
mod legacy;
use sace_server::cli;

fn main() -> ExitCode {
    // Cargo runs this executable as `RUSTC_WRAPPER` for the in-process Rust adapter's flag
    // capture: answer that before any argument parsing.
    if let Some(code) = sace_adapter_rs::rustc_wrapper_entry() {
        std::process::exit(code);
    }
    let args: Vec<_> = std::env::args().skip(1).collect();
    if args.first().is_some_and(|arg| arg == "server") {
        return legacy::main();
    }
    cli::entry(&args)
}
