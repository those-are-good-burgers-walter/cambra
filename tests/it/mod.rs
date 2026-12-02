//! The integration tests, as a `cfg(test)` module of the library (`src/lib.rs`).
//!
//! They are part of the library's own test build rather than a crate linking the library, so
//! the suite compiles the library once: a test crate would need the library compiled again
//! without `cfg(test)`, the largest compile in the suite. They still reach it through its
//! public paths, `cambra::` (the library names itself so in test builds), and each file under
//! `tests/it/` is a module here. The tests that cannot be part of the suite are top-level
//! `tests/*.rs` files, each declared as a `[[test]]` in `Cargo.toml` with the reason;
//! [`test_layout`] fails on a top-level file that is not, and on a module file no `mod` line
//! names.

// Support modules the test modules share, mounted once: a file loaded as two
// modules of one crate is two copies of it (`clippy::duplicate_mod`).
#[path = "../support/differential.rs"]
mod differential;
#[path = "../support/panic_message.rs"]
mod panic_message;
#[path = "../support/quiet_panics.rs"]
mod quiet_panics;
#[path = "../support/serving.rs"]
mod serving;
#[path = "../type_gen/mod.rs"]
mod type_gen;

pub(crate) mod alloc_probe;
mod binding_nodes;
mod chl_parser_roundtrip;
mod cli_driver_convergence;
mod compilation_pipeline;
mod constraint_order_fuzz;
mod differential_interp;
mod dispatch_cli;
mod editor_grammars;
mod generated_pairs;
mod hot_reload;
mod http_server;
mod inference_variants;
mod inspector_wire;
mod live_keys_readers;
mod loop_body_binding_cost;
mod nested_extract_allocations;
mod nested_filter_cost;
mod predicate_sharing;
mod predicate_sharing_review;
mod program_teardown;
// The gallery stays at `tests/programs/`: its `program.cambra` paths are read at run time
// and recorded in the inspector's dumps (`inspector_wire.rs`). Its root is `mod.rs` rather than
// `main.rs`, which autodiscovery would build as a binary of its own.
#[path = "../programs/mod.rs"]
mod programs;
mod reserve_port;
mod scope_walk_allocations;
mod std_root;
mod subtype_transitivity_fuzz;
mod test_layout;
mod test_sink;
mod type_check;
mod type_predicates;

/// The `cambra` command line, run as this test executable.
///
/// The suite builds no `cambra` executable: that would need the library compiled again
/// without `cfg(test)` (`Cargo.toml`, above the `[[bin]]`). A test spawns this executable
/// instead, with [`AS_CLI`] set and [`HARNESS_ARGS`] ahead of the command line's arguments.
/// libtest's `main` then runs [`as_cli`] alone, which runs the command line and exits with its
/// status.
///
/// The command line runs inside `main` rather than before it, because it reaches Z3, whose C++
/// static constructors run before `main` in an order the linker chooses. Before `main`,
/// [`set_stdout_aside`] only moves the standard output away from libtest's banner.
pub(crate) mod cli {
    use std::io::Write as _;
    use std::path::PathBuf;
    use std::process::Command;
    use std::sync::atomic::{AtomicI32, Ordering};

    /// Set in a spawned test executable's environment to make it the command line.
    pub(crate) const AS_CLI: &str = "CAMBRA_TEST_AS_CLI";

    /// libtest's arguments that run [`as_cli`] alone, without capturing its output. One test
    /// thread also turns off libtest's report of a test running past 60 seconds, which would
    /// print into the command line's output. The command line's arguments follow the `--`:
    /// libtest reads them as further `--exact` name filters, which name no test.
    pub(crate) const HARNESS_ARGS: [&str; 6] = [
        "--exact",
        "--test-threads=1",
        "--no-capture",
        "--quiet",
        "it::cli::as_cli",
        "--",
    ];

    /// This test executable, which runs as `cambra` under [`AS_CLI`] with [`HARNESS_ARGS`]:
    /// for a caller that spawns it through another program and passes both there.
    pub(crate) fn executable() -> PathBuf {
        std::env::current_exe().expect("the test executable has a path")
    }

    /// `cambra`, with none of the command line's arguments yet.
    pub(crate) fn command() -> Command {
        let mut command = Command::new(executable());
        command.env(AS_CLI, "1").args(HARNESS_ARGS);
        command
    }

    /// The process's standard output while [`set_stdout_aside`] points file descriptor 1 at
    /// `/dev/null`, or -1.
    static STDOUT: AtomicI32 = AtomicI32::new(-1);

    /// Points the standard output at `/dev/null` until [`as_cli`] restores it, when this
    /// process was spawned as the command line, so libtest's banner does not reach the
    /// command line's output.
    ///
    /// This runs before `main`. It calls only `libc`, so it depends on no other static
    /// initializer having run.
    #[ctor::ctor(unsafe)]
    fn set_stdout_aside() {
        if std::env::var_os(AS_CLI).is_none() {
            return;
        }
        // SAFETY: each call takes and returns file descriptors only; a failure leaves
        // `STDOUT` at -1, which `as_cli` reports.
        unsafe {
            let saved = libc::fcntl(1, libc::F_DUPFD_CLOEXEC, 3);
            if saved < 0 {
                return;
            }
            let null = libc::open(c"/dev/null".as_ptr(), libc::O_WRONLY | libc::O_CLOEXEC);
            if null < 0 || libc::dup2(null, 1) < 0 {
                libc::close(saved);
                return;
            }
            libc::close(null);
            STDOUT.store(saved, Ordering::Relaxed);
        }
    }

    /// Runs the command line and exits, when this process was spawned as it; passes
    /// otherwise.
    ///
    /// The command line runs on a thread named `main` with an 8 MiB stack, the main thread
    /// an executable's `main` gets on Linux and macOS. `SIGPIPE` is ignored, as the Rust
    /// runtime's start-up ignores it before any `main`, so a write to a closed pipe is an error
    /// the command line reports rather than a signal that kills it. A panic exits with the status an
    /// executable's panicking `main` would, its message already printed by the panic hook.
    #[test]
    fn as_cli() {
        if std::env::var_os(AS_CLI).is_none() {
            return;
        }
        let saved = STDOUT.load(Ordering::Relaxed);
        assert!(
            saved >= 0,
            "the standard output was not set aside before `main`"
        );
        // Whatever libtest left buffered goes to `/dev/null`.
        std::io::stdout()
            .flush()
            .expect("the standard output flushes");
        // SAFETY: `saved` is the descriptor `set_stdout_aside` duplicated, owned by nothing
        // else.
        unsafe {
            assert!(libc::dup2(saved, 1) >= 0, "the standard output is restored");
            libc::close(saved);
        }
        let mut args = std::env::args();
        let name = args
            .next()
            .expect("the executable's name is the first argument");
        let args: Vec<String> = std::iter::once(name)
            .chain(args.skip_while(|arg| arg != "--").skip(1))
            .collect();
        let main = std::thread::Builder::new()
            .name("main".to_owned())
            .stack_size(8 << 20)
            .spawn(move || crate::cli::main_with_args(args))
            .expect("the command line's thread spawns");
        let status = match main.join() {
            Ok(()) => 0,
            Err(_) => 101,
        };
        std::process::exit(status);
    }
}
