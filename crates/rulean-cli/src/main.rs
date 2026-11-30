//! The `rulean` command line.
//!
//! The commands and the exit codes follow section 09 of the specification.

use std::process::ExitCode;

mod check;
mod diff;
mod exit;
mod explain;
mod limits;
mod olean;
mod pack;
mod report;
mod stats;
mod tier;

use exit::Code;

const USAGE: &str = "\
usage: rulean <command> [options]

commands:
  check <INPUT>     check an export (.ndjson, .rlb or \"-\" for standard input)
                    --profile <id>: the semantics profile, from the input by default
                    --report <file>: write the JSON report
                    --format text|json: the format of standard output
                    --trust-primitives-by-name: keep the extensions on a pin mismatch
                    --engine F|R: engine F with engine F inference only, or engine
                    R only (by default, engine V first, then engine F for
                    conversion only for each declaration that V declines)
                    --engine V: engine V first; with F or R, that engine checks
                    each declaration that V declines
                    --confirm default|all: the queries where engine R confirms engine F
                    --parse-only: parse the export and check nothing
                    --max-memory <size>|none: the memory limit, for example 8G
                    (0.8 times the physical memory by default)
                    --timeout <time>: the wall time limit, for example 90s or 2h
                    --threads <n>: the number of workers, 1 by default; the
                    workers share the frozen store of the main checker
                    --axioms <list>|any: the axioms that a theorem can use, for
                    example std or std,A.b (any by default; exit 5 if not)
                    --session on|off: keep the caches across declarations
                    (on by default)
                    --session-copies <percent>: the largest number of nodes
                    that the session copies, as a percent of the parse (25)
                    --theorem-tier on|off|auto: skip the private lines of a
                    theorem value in the parse and read them again for its
                    check (auto: on for a file of 1 GiB or more)
  diff <INPUT> --against <CMD>
                    check an export with rulean and with the command CMD, and
                    compare the verdicts (exit 0 if they are the same, 1 if not)
  explain <INPUT> <DECL>
                    check an export up to the declaration DECL and print the
                    rules that the checker applies to DECL (takes --profile,
                    --engine and --confirm)
  olean <MODULE>... check modules and their imports from .olean files
                    --path <dir>: a directory of the search path, more than one
                    is allowed (LEAN_PATH by default); takes the options of check
  pack <INPUT> -o|--output <OUT.rlb>
                    write the binary format of an NDJSON export, which
                    `check` reads with less parse work
                    --keep <name>: write only the declarations that this
                    declaration needs, more than one is allowed
  stats <INPUT>     read an NDJSON export with one pass and print the measures
                    of spec perf/20.4: the expression lines, and the lines that
                    only the value of one theorem reaches (no check)
                    --parse: then parse the export into a store and print the
                    interns that find an equal node (the memory of the store)
  version           print the version and the build facts
  help              print this text (also `--help` after a command)

See docs/spec/09-integration.md for the full command line.";

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    run(&args).into()
}

fn run(args: &[String]) -> Code {
    let Some(command) = args.first() else {
        eprintln!("{USAGE}");
        return Code::Usage;
    };
    // `rulean check --help` prints the help text, and it does not check a file with the name `--help`.
    if args[1..].iter().any(|a| a == "--help" || a == "-h") {
        println!("{USAGE}");
        return Code::Accept;
    }
    match command.as_str() {
        "help" | "-h" | "--help" => {
            println!("{USAGE}");
            Code::Accept
        }
        "version" | "-V" | "--version" => {
            println!("{}", version_text());
            Code::Accept
        }
        "check" => check::run(&args[1..]),
        "olean" => olean::run(&args[1..]),
        "pack" => pack::run(&args[1..]),
        "diff" => diff::run(&args[1..]),
        "explain" => explain::run(&args[1..]),
        "stats" => stats::run(&args[1..]),
        other => {
            eprintln!("rulean: unknown command `{other}`\n\n{USAGE}");
            Code::Usage
        }
    }
}

fn version_text() -> String {
    let mut ids = Vec::new();
    for p in rulean_core::profile::PROFILES {
        ids.push(p.id());
    }
    format!(
        "rulean {}\nprofiles: {}\nhandles: {}-bit\nsha256: {}\nbuild: unverified",
        env!("CARGO_PKG_VERSION"),
        ids.join(", "),
        rulean_store::Raw::BITS,
        if rulean_io::sha::Sha256::new().hardware() {
            "the SHA instructions of the CPU"
        } else {
            "portable"
        }
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run_strs(args: &[&str]) -> Code {
        let owned: Vec<String> = args.iter().map(|s| (*s).to_owned()).collect();
        run(&owned)
    }

    #[test]
    fn no_arguments_is_a_usage_error() {
        assert_eq!(run_strs(&[]), Code::Usage);
    }

    #[test]
    fn unknown_command_is_a_usage_error() {
        assert_eq!(run_strs(&["frobnicate"]), Code::Usage);
    }

    #[test]
    fn help_and_version_succeed() {
        assert_eq!(run_strs(&["help"]), Code::Accept);
        assert_eq!(run_strs(&["version"]), Code::Accept);
    }

    #[test]
    fn help_after_a_command_succeeds() {
        assert_eq!(run_strs(&["check", "--help"]), Code::Accept);
        assert_eq!(run_strs(&["olean", "-h"]), Code::Accept);
        assert_eq!(run_strs(&["pack", "x.ndjson", "--help"]), Code::Accept);
    }

    #[test]
    fn the_help_text_has_each_option_of_check() {
        for o in [
            "--profile",
            "--report",
            "--format",
            "--engine",
            "--confirm",
            "--parse-only",
            "--max-memory",
            "--timeout",
            "--threads",
        ] {
            assert!(USAGE.contains(o), "{o}");
        }
    }

    #[test]
    fn commands_check_their_arguments() {
        assert_eq!(run_strs(&["check"]), Code::Usage);
        assert_eq!(run_strs(&["check", "no-such-file.ndjson"]), Code::Input);
        assert_eq!(run_strs(&["olean"]), Code::Usage);
        assert_eq!(
            run_strs(&["olean", "--path", "/no/such/rulean/dir", "No.Such.Module"]),
            Code::Input
        );
        assert_eq!(run_strs(&["pack"]), Code::Usage);
        assert_eq!(run_strs(&["stats"]), Code::Usage);
        assert_eq!(run_strs(&["stats", "no-such-file.ndjson"]), Code::Input);
    }

    #[test]
    fn version_names_the_package_version() {
        let t = version_text();
        assert!(t.starts_with(&format!("rulean {}", env!("CARGO_PKG_VERSION"))));
        assert!(t.contains("profiles: v4.35, v4.37"));
        assert!(t.contains(&format!("handles: {}-bit", rulean_store::Raw::BITS)));
    }
}
