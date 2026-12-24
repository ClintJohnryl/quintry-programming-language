//! End-to-end tests for the `quintry` CLI, focused on `check [--explain]`.
//!
//! Each test runs the real binary in a fresh temporary directory. Explanations
//! are diagnostics on stderr; stdout and exit codes must stay unchanged.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn temp_dir(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("cli_{name}"));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn write(dir: &Path, name: &str, source: &str) {
    fs::write(dir.join(name), source).expect("write source");
}

fn run(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_quintry"))
        .args(args)
        .current_dir(dir)
        .output()
        .expect("run quintry")
}

fn stderr(output: &Output) -> String {
    String::from_utf8_lossy(&output.stderr).into_owned()
}

fn stdout(output: &Output) -> String {
    String::from_utf8_lossy(&output.stdout).into_owned()
}

fn explanation_count(text: &str) -> usize {
    text.matches("explanation[").count()
}

const VERIFIED: &str = "theorem ok(A: prop): A -> A { intro a: A { exact a; } }\n";
const INVALID: &str = "theorem bad(A: prop, B: prop): A -> B { assume h: A; exact h; }\n";
const UNPROVEN: &str = "theorem missing(A: prop): A -> A { }\n";
const ELABORATION_FAILURE: &str = "theorem typo(A: prop): A { exact nope; }\n";

#[test]
fn text_output_matches_on_both_engines() {
    let dir = temp_dir("text");
    write(
        &dir,
        "text.q",
        "fn main() -> Text {\n    let name = \"Quintry\";\n    println(\"héllo \" + name);\n    name + \" ✓\"\n}\n",
    );
    let expected = "héllo Quintry\nQuintry ✓\n";
    for engine in ["interpreter", "cranelift"] {
        let output = run(&dir, &["run", "--engine", engine, "text.q"]);
        assert!(output.status.success(), "{engine}: {}", stderr(&output));
        assert_eq!(stdout(&output), expected, "engine {engine}");
    }
}

#[test]
fn print_outputs_the_same_on_both_engines() {
    let dir = temp_dir("print");
    write(
        &dir,
        "print.q",
        "fn main() -> Int { print(1); print(false); println(42); 7 }\n",
    );
    for engine in ["interpreter", "cranelift"] {
        let output = run(&dir, &["run", "--engine", engine, "print.q"]);
        assert!(output.status.success(), "{engine}: {}", stderr(&output));
        assert_eq!(stdout(&output), "1false42\n7\n", "engine {engine}");
    }
}

#[test]
fn check_without_explain_is_unchanged() {
    let dir = temp_dir("plain");
    write(&dir, "verified.q", VERIFIED);
    write(&dir, "invalid.q", INVALID);

    let verified = run(&dir, &["check", "verified.q"]);
    assert!(verified.status.success());
    assert_eq!(stdout(&verified), "");
    assert_eq!(stderr(&verified), "");
    assert_eq!(explanation_count(&stderr(&verified)), 0);

    let invalid = run(&dir, &["check", "invalid.q"]);
    assert_eq!(invalid.status.code(), Some(1));
    assert!(stderr(&invalid).contains("error[E1006]"));
    // No explanation is emitted without the flag.
    assert_eq!(explanation_count(&stderr(&invalid)), 0);
}

#[test]
fn explain_flag_works_before_and_after_the_file() {
    let dir = temp_dir("flag_order");
    write(&dir, "verified.q", VERIFIED);

    let after = run(&dir, &["check", "verified.q", "--explain"]);
    let before = run(&dir, &["check", "--explain", "verified.q"]);

    for output in [&after, &before] {
        assert!(output.status.success());
        let text = stderr(output);
        assert_eq!(explanation_count(&text), 1, "{text}");
        assert!(text.contains("explanation[verified]"), "{text}");
        assert!(text.contains("theorem `ok`"), "{text}");
        assert!(text.contains("VERIFIED"), "{text}");
    }
    assert_eq!(stderr(&after), stderr(&before));
}

#[test]
fn multiple_theorems_are_explained_individually() {
    let dir = temp_dir("multiple");
    write(&dir, "many.q", &format!("{VERIFIED}{INVALID}{UNPROVEN}"));

    let output = run(&dir, &["check", "many.q", "--explain"]);
    // The rejected proof is an error, so the command fails; statuses are
    // unchanged by explaining them.
    assert_eq!(output.status.code(), Some(1));
    let text = stderr(&output);
    assert_eq!(explanation_count(&text), 3, "{text}");
    assert!(text.contains("theorem `ok` (VERIFIED)"), "{text}");
    assert!(text.contains("theorem `bad` (INVALID)"), "{text}");
    assert!(text.contains("theorem `missing` (UNPROVEN)"), "{text}");
}

#[test]
fn multiple_modules_are_attributed() {
    let dir = temp_dir("modules");
    write(
        &dir,
        "main.q",
        "mod sub;\ntheorem root(A: prop): A -> A { intro a: A { exact a; } }\n",
    );
    write(
        &dir,
        "sub.q",
        "theorem nested(A: prop): A && A { assume a: A; exact a; }\n",
    );

    let output = run(&dir, &["check", "main.q", "--explain"]);
    assert_eq!(output.status.code(), Some(1));
    let text = stderr(&output);
    assert_eq!(explanation_count(&text), 2, "{text}");
    // Each explanation names the module its theorem was declared in.
    assert!(text.contains("theorem `root` (VERIFIED)"), "{text}");
    assert!(text.contains("main.q:"), "{text}");
    assert!(text.contains("theorem `nested` (INVALID)"), "{text}");
    assert!(text.contains("sub.q:"), "{text}");
}

#[test]
fn files_without_theorems_have_no_explanations() {
    let dir = temp_dir("no_theorems");
    write(&dir, "program.q", "fn main() -> Int { 1 }\n");

    let output = run(&dir, &["check", "program.q", "--explain"]);
    assert!(output.status.success());
    assert_eq!(explanation_count(&stderr(&output)), 0);
    assert_eq!(stderr(&output), "");
}

#[test]
fn invalid_proofs_explain_the_kernel_rejection() {
    let dir = temp_dir("invalid");
    write(&dir, "invalid.q", INVALID);

    let output = run(&dir, &["check", "invalid.q", "--explain"]);
    assert_eq!(output.status.code(), Some(1));
    let text = stderr(&output);
    assert!(text.contains("explanation[implication-failure]"), "{text}");
    assert!(text.contains("INVALID"), "{text}");
    assert!(text.contains("the QPT kernel rejected the proof"), "{text}");
    // Suggestions are explicitly not verified fixes.
    assert!(text.contains("suggestion (not verified)"), "{text}");
    // The explanation carries a source location.
    assert!(text.contains("invalid.q:1:"), "{text}");
}

#[test]
fn unproven_theorems_are_explained_without_becoming_invalid() {
    let dir = temp_dir("unproven");
    write(&dir, "unproven.q", UNPROVEN);

    let output = run(&dir, &["check", "unproven.q", "--explain"]);
    // A missing proof is a warning, never a failure.
    assert!(output.status.success());
    let text = stderr(&output);
    assert!(text.contains("explanation[unproven]"), "{text}");
    assert!(text.contains("(UNPROVEN)"), "{text}");
    assert!(!text.contains("INVALID"), "{text}");
    assert!(text.contains("suggestion (not verified)"), "{text}");
}

#[test]
fn elaboration_failures_are_not_reported_as_kernel_rejections() {
    let dir = temp_dir("elaboration");
    write(&dir, "elaboration.q", ELABORATION_FAILURE);

    let output = run(&dir, &["check", "elaboration.q", "--explain"]);
    assert_eq!(output.status.code(), Some(1));
    let text = stderr(&output);
    assert!(text.contains("explanation[assumption-failure]"), "{text}");
    assert!(text.contains("(UNPROVEN)"), "{text}");
    assert!(text.contains("could not be elaborated"), "{text}");
    assert!(!text.contains("kernel rejected"), "{text}");
}

#[test]
fn missing_provenance_is_handled_gracefully() {
    // A theorem without a proof has no proof events at all: the explanation
    // must still be produced from the theorem report alone.
    let dir = temp_dir("provenance");
    write(&dir, "unproven.q", UNPROVEN);

    let output = run(&dir, &["check", "unproven.q", "--explain"]);
    assert!(output.status.success());
    let text = stderr(&output);
    assert!(text.contains("the kernel has not seen a proof"), "{text}");
}

#[test]
fn explain_without_a_file_is_rejected() {
    let dir = temp_dir("no_file");
    let output = run(&dir, &["check", "--explain"]);
    assert_eq!(output.status.code(), Some(2));
    assert!(stderr(&output).contains("no input file"));
}

#[test]
fn unknown_check_options_are_rejected() {
    let dir = temp_dir("unknown_option");
    write(&dir, "verified.q", VERIFIED);
    let output = run(&dir, &["check", "--nope", "verified.q"]);
    assert_eq!(output.status.code(), Some(2));
    assert!(stderr(&output).contains("unknown option `--nope`"));
}

#[test]
fn duplicate_file_arguments_are_rejected() {
    let dir = temp_dir("two_files");
    write(&dir, "verified.q", VERIFIED);
    let output = run(&dir, &["check", "verified.q", "verified.q"]);
    assert_eq!(output.status.code(), Some(2));
    assert!(stderr(&output).contains("unexpected argument"));
}

// ---------------------------------------------------------------------------
// Help, version and projects
// ---------------------------------------------------------------------------

fn exists(dir: &Path, path: &str) -> bool {
    dir.join(path).exists()
}

fn read(dir: &Path, path: &str) -> String {
    fs::read_to_string(dir.join(path)).unwrap_or_else(|e| panic!("read {path}: {e}"))
}

#[test]
fn help_lists_the_commands() {
    let dir = temp_dir("help");
    for flag in ["--help", "-h", "help"] {
        let output = run(&dir, &[flag]);
        assert!(output.status.success(), "{flag}");
        let text = stdout(&output);
        for command in ["new", "check", "build", "run", "--explain"] {
            assert!(text.contains(command), "{flag}: {text}");
        }
    }
}

#[test]
fn version_comes_from_cargo_metadata() {
    let dir = temp_dir("version");
    for flag in ["--version", "-V", "version"] {
        let output = run(&dir, &[flag]);
        assert!(output.status.success(), "{flag}");
        assert_eq!(
            stdout(&output),
            format!("quintry {}\n", env!("CARGO_PKG_VERSION")),
            "{flag}"
        );
    }
}

#[test]
fn new_creates_a_runnable_project() {
    let dir = temp_dir("new");
    let created = run(&dir, &["new", "hello"]);
    assert!(created.status.success(), "{}", stderr(&created));
    assert!(exists(&dir, "hello/quintry.toml"));
    assert!(exists(&dir, "hello/src/main.q"));
    assert!(read(&dir, "hello/quintry.toml").contains("entry = \"src/main.q\""));

    let checked = run(&dir, &["check", "hello"]);
    assert!(checked.status.success(), "{}", stderr(&checked));

    let executed = run(&dir, &["run", "hello"]);
    assert!(executed.status.success(), "{}", stderr(&executed));
    assert_eq!(stdout(&executed), "Hello, hello!\n");

    let built = run(&dir, &["build", "hello"]);
    assert!(built.status.success(), "{}", stderr(&built));
    let executable = dir.join(if cfg!(windows) {
        "hello/build/main.exe"
    } else {
        "hello/build/main"
    });
    assert!(executable.is_file(), "{}", executable.display());
}

#[test]
fn new_rejects_invalid_names() {
    let dir = temp_dir("new_invalid");
    for name in ["bad name", "con", ".", "..", "-x"] {
        let output = run(&dir, &["new", name]);
        assert_eq!(output.status.code(), Some(1), "{name}: {}", stderr(&output));
        assert!(stderr(&output).contains("error:"), "{name}");
    }
}

#[test]
fn new_refuses_to_overwrite() {
    let dir = temp_dir("new_existing");
    fs::create_dir_all(dir.join("hello")).unwrap();
    fs::write(dir.join("hello/keep.txt"), "precious").unwrap();
    let output = run(&dir, &["new", "hello"]);
    assert_eq!(output.status.code(), Some(1));
    assert!(stderr(&output).contains("already exists"));
    assert_eq!(read(&dir, "hello/keep.txt"), "precious");
}

#[test]
fn project_paths_are_accepted() {
    let dir = temp_dir("project_paths");
    // Nested creation: the final component is the project name.
    let output = run(&dir, &["new", "apps/hello"]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert!(exists(&dir, "apps/hello/quintry.toml"));

    // Directory, manifest, and absolute path are equivalent inputs.
    for input in [
        "apps/hello".to_string(),
        "apps/hello/quintry.toml".to_string(),
        dir.join("apps/hello").display().to_string(),
    ] {
        let output = run(&dir, &["check", &input]);
        assert!(output.status.success(), "{input}: {}", stderr(&output));
    }
}

#[test]
fn project_config_drives_the_entry_point() {
    let dir = temp_dir("project_config");
    fs::create_dir_all(dir.join("custom/src")).unwrap();
    fs::write(
        dir.join("custom/quintry.toml"),
        "[project]\nname = \"custom\"\nentry = \"src/app.q\"\n",
    )
    .unwrap();
    fs::write(
        dir.join("custom/src/app.q"),
        "fn main() -> Int { 41 + 1 }\n",
    )
    .unwrap();

    let output = run(&dir, &["run", "custom"]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "42\n");
}

#[test]
fn malformed_project_config_is_rejected() {
    let dir = temp_dir("project_bad_config");
    fs::create_dir_all(dir.join("broken")).unwrap();
    fs::write(dir.join("broken/quintry.toml"), "this is not a manifest").unwrap();
    let output = run(&dir, &["check", "broken"]);
    assert_eq!(output.status.code(), Some(2));
    assert!(stderr(&output).contains("invalid"), "{}", stderr(&output));
}

#[test]
fn invalid_source_reports_diagnostics() {
    let dir = temp_dir("invalid_source");
    write(&dir, "bad.q", "fn main() { missing }\n");
    for command in ["check", "run", "build"] {
        let output = run(&dir, &[command, "bad.q"]);
        assert_eq!(output.status.code(), Some(1), "{command}");
        assert!(
            stderr(&output).contains("error[E0301]"),
            "{command}: {}",
            stderr(&output)
        );
    }
}

#[test]
fn missing_files_are_reported() {
    let dir = temp_dir("missing");
    for command in ["check", "run", "build"] {
        let output = run(&dir, &[command, "nope.q"]);
        assert_eq!(output.status.code(), Some(1), "{command}");
        assert!(
            stderr(&output).contains("cannot load module"),
            "{command}: {}",
            stderr(&output)
        );
    }
}

#[test]
fn build_of_a_plain_file_writes_into_the_working_directory() {
    let dir = temp_dir("build_file");
    write(&dir, "program.q", "fn main() -> Int { 1 }\n");
    let output = run(&dir, &["build", "program.q"]);
    assert!(output.status.success(), "{}", stderr(&output));
    let executable = dir.join(if cfg!(windows) {
        "build/program.exe"
    } else {
        "build/program"
    });
    assert!(executable.is_file(), "{}", executable.display());
}

// ---------------------------------------------------------------------------
// Contracts
// ---------------------------------------------------------------------------

#[test]
fn contract_explanations_appear_with_explain() {
    let dir = temp_dir("contracts");
    write(
        &dir,
        "contracts.q",
        "fn f(a: Bool, b: Bool)\n    requires a\n    ensures a\n    ensures b\n{\n}\n",
    );

    // Plain check: the unproven clause is a warning, never an error.
    let plain = run(&dir, &["check", "contracts.q"]);
    assert_eq!(plain.status.code(), Some(0), "{}", stderr(&plain));
    let text = stderr(&plain);
    assert!(text.contains("W0302"), "{text}");
    assert_eq!(explanation_count(&text), 0);

    let explained = run(&dir, &["check", "contracts.q", "--explain"]);
    let text = stderr(&explained);
    assert_eq!(explanation_count(&text), 2, "{text}");
    assert!(text.contains("explanation[verified]"), "{text}");
    assert!(text.contains("explanation[unproven]"), "{text}");
    assert!(text.contains("goal:"), "{text}");
}

#[test]
fn refuted_contract_fails_the_check() {
    let dir = temp_dir("contract_refuted");
    write(&dir, "bad.q", "fn f() ensures false { }\n");
    let output = run(&dir, &["check", "bad.q", "--explain"]);
    assert_eq!(output.status.code(), Some(1));
    let text = stderr(&output);
    assert!(text.contains("E1007"), "{text}");
    assert!(text.contains("explanation[contract-refuted]"), "{text}");
    assert!(text.contains("(INVALID)"), "{text}");
}

// ---------------------------------------------------------------------------
// Call-site preconditions
// ---------------------------------------------------------------------------

#[test]
fn call_site_contract_diagnostics_and_exit_codes() {
    let dir = temp_dir("call_site");
    // UNPROVEN is a warning: the program still checks successfully.
    write(
        &dir,
        "calls.q",
        "fn positive(value: Int) requires value > 0 { }\nfn main() { let x = 5; positive(x); }\n",
    );
    let output = run(&dir, &["check", "calls.q", "--explain"]);
    assert_eq!(output.status.code(), Some(0), "{}", stderr(&output));
    let text = stderr(&output);
    assert!(text.contains("W0303"), "{text}");
    assert!(text.contains("explanation[unproven]"), "{text}");
    assert!(text.contains("call to `positive`"), "{text}");
    assert!(!text.contains("E1009"), "{text}");

    // A refuted precondition is an error.
    write(
        &dir,
        "bad.q",
        "fn positive(value: Int) requires value > 0 { }\n\
         fn main() { let x = 5; if x > 0 { } else { positive(x); }; }\n",
    );
    let output = run(&dir, &["check", "bad.q", "--explain"]);
    assert_eq!(output.status.code(), Some(1));
    let text = stderr(&output);
    assert!(text.contains("E1009"), "{text}");
    assert!(text.contains("explanation[contract-refuted]"), "{text}");
    assert!(text.contains("(INVALID)"), "{text}");
}

// ---------------------------------------------------------------------------
// Standalone executables
// ---------------------------------------------------------------------------

#[test]
fn build_produces_a_runnable_executable() {
    let dir = temp_dir("aot");
    let created = run(&dir, &["new", "hello"]);
    assert!(created.status.success(), "{}", stderr(&created));

    let built = run(&dir, &["build", "hello"]);
    assert!(built.status.success(), "{}", stderr(&built));
    let executable = dir.join(if cfg!(windows) {
        "hello/build/main.exe"
    } else {
        "hello/build/main"
    });
    assert!(executable.is_file(), "{}", executable.display());

    let output = Command::new(&executable)
        .output()
        .expect("run the built executable");
    assert!(output.status.success());
    assert_eq!(String::from_utf8_lossy(&output.stdout), "Hello, hello!\n");
}

#[test]
fn built_executable_prints_return_values_like_run() {
    let dir = temp_dir("aot_return");
    write(&dir, "program.q", "fn main() -> Int { 41 + 1 }\n");
    let built = run(&dir, &["build", "program.q"]);
    assert!(built.status.success(), "{}", stderr(&built));
    let executable = dir.join(if cfg!(windows) {
        "build/program.exe"
    } else {
        "build/program"
    });
    let output = Command::new(&executable)
        .output()
        .expect("run the built executable");
    assert!(output.status.success());
    assert_eq!(String::from_utf8_lossy(&output.stdout), "42\n");
}

// ---------------------------------------------------------------------------
// Input
// ---------------------------------------------------------------------------

fn run_command_with_stdin(mut command: Command, stdin: &str) -> Output {
    use std::io::Write as _;
    use std::process::Stdio;
    command
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut child = command.spawn().expect("spawn");
    child
        .stdin
        .as_mut()
        .expect("stdin")
        .write_all(stdin.as_bytes())
        .expect("write stdin");
    child.wait_with_output().expect("wait")
}

fn run_with_stdin(dir: &Path, args: &[&str], stdin: &str) -> Output {
    let mut command = Command::new(env!("CARGO_BIN_EXE_quintry"));
    command.args(args).current_dir(dir);
    run_command_with_stdin(command, stdin)
}

#[test]
fn input_reads_stdin_on_both_engines() {
    let dir = temp_dir("input");
    write(
        &dir,
        "input.q",
        "fn main() { let name = input(); println(\"Hello, \" + name + \"!\"); }\n",
    );
    for engine in ["interpreter", "cranelift"] {
        let output = run_with_stdin(
            &dir,
            &["run", "--engine", engine, "input.q"],
            "Wörld 世界\n",
        );
        assert!(output.status.success(), "{engine}: {}", stderr(&output));
        assert_eq!(stdout(&output), "Hello, Wörld 世界!\n", "{engine}");
    }
    // EOF yields empty text.
    let output = run_with_stdin(&dir, &["run", "input.q"], "");
    assert!(output.status.success());
    assert_eq!(stdout(&output), "Hello, !\n");
}

#[test]
fn built_executable_reads_stdin() {
    let dir = temp_dir("aot_input");
    write(
        &dir,
        "input.q",
        "fn main() { let name = input(); println(name); }\n",
    );
    let built = run(&dir, &["build", "input.q"]);
    assert!(built.status.success(), "{}", stderr(&built));
    let executable = dir.join(if cfg!(windows) {
        "build/input.exe"
    } else {
        "build/input"
    });
    let output = run_command_with_stdin(Command::new(&executable), "Quintry\n");
    assert!(output.status.success());
    assert_eq!(stdout(&output), "Quintry\n");
}

#[test]
fn interpolation_and_to_string_match_on_both_engines() {
    let dir = temp_dir("interpolation");
    write(
        &dir,
        "interp.q",
        "fn main() {\n    let name = \"Quintry\";\n    let version = 1;\n    println(\"Welcome to {name}!\");\n    println(\"Version: {version} {{{name}}}\");\n    println(to_string(40 + 2));\n}\n",
    );
    for engine in ["interpreter", "cranelift"] {
        let output = run(&dir, &["run", "--engine", engine, "interp.q"]);
        assert!(output.status.success(), "{engine}: {}", stderr(&output));
        assert_eq!(
            stdout(&output),
            "Welcome to Quintry!\nVersion: 1 {Quintry}\n42\n",
            "{engine}"
        );
    }
}

// ---------------------------------------------------------------------------
// Bundled examples
// ---------------------------------------------------------------------------

#[test]
fn bundled_examples_compile_and_run() {
    let examples = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    let dir = temp_dir("examples");
    let mut entries: Vec<PathBuf> = fs::read_dir(&examples)
        .expect("read examples/")
        .filter_map(|entry| entry.ok().map(|e| e.path()))
        .filter(|path| path.extension().is_some_and(|ext| ext == "q"))
        .collect();
    entries.sort();
    assert!(entries.len() >= 10, "expected the release examples");

    for path in entries {
        let name = path.file_name().unwrap().to_string_lossy().into_owned();
        let source = fs::read_to_string(&path).expect("read example");
        write(&dir, &name, &source);
        let stdin = if name == "06_input.q" { "Tester\n" } else { "" };
        let output = run_with_stdin(&dir, &["run", &name], stdin);
        assert!(
            output.status.success(),
            "{name} failed: {}",
            stderr(&output)
        );
        assert!(!stdout(&output).is_empty(), "{name} printed nothing");
    }
}
