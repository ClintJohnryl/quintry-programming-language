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
