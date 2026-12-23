#![forbid(unsafe_code)]

//! `quintry` - command-line driver for the Quintry compiler.
//!
//! Commands:
//!   quintry lex <file>            print the token stream of a file
//!   quintry parse <file>          print the AST and diagnostics of a file
//!   quintry check <file>          run semantic analysis and print diagnostics
//!   quintry hir <file>            print the typed HIR and diagnostics (development)
//!   quintry mir <file>            print the lowered MIR and diagnostics
//!   quintry run [--trace] <file>  validate, execute and print the result

use std::io::Write;
use std::path::Path;
use std::process::ExitCode;

use qsc::ast::sexpr;
use qsc::diag::{Diag, LineIndex, Severity};
use qsc::hir::HirModule;
use qsc::lexer::lex;
use qsc::mir::interp::{ExecutionResult, InterpreterConfig, RuntimeError, Value, interpret};
use qsc::mir::lower::lower;
use qsc::mir::validate::validate;
use qsc::parser::parse;
use qsc::sema::{SemaDiagnostic, SourceProvider, analyze};

const USAGE: &str =
    "usage: quintry <lex|parse|check|hir|mir|run> <file>\n       quintry run --trace <file>";

/// Reads module files from the filesystem.
struct FsProvider;

impl SourceProvider for FsProvider {
    fn read(&mut self, path: &Path) -> Result<String, String> {
        std::fs::read_to_string(path).map_err(|err| err.to_string())
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.as_slice() {
        [cmd, file] if cmd.as_str() == "lex" => lex_file(file),
        [cmd, file] if cmd.as_str() == "parse" => parse_file(file),
        [cmd, file] if cmd.as_str() == "check" => analyze_file(file, false),
        [cmd, file] if cmd.as_str() == "hir" => analyze_file(file, true),
        [cmd, file] if cmd.as_str() == "mir" => mir_file(file),
        [cmd, file] if cmd.as_str() == "run" => run_file(file, false),
        [cmd, flag, file] if cmd.as_str() == "run" && flag.as_str() == "--trace" => {
            run_file(file, true)
        }
        _ => {
            eprintln!("{USAGE}");
            ExitCode::from(2)
        }
    }
}

fn read_source(path: &str) -> Option<String> {
    match std::fs::read_to_string(path) {
        Ok(src) => Some(src),
        Err(err) => {
            eprintln!("error: cannot read `{path}`: {err}");
            None
        }
    }
}

/// Writes to stdout; returns an exit code if the caller should stop.
fn print_stdout(text: &str) -> Option<ExitCode> {
    let mut stdout = std::io::stdout().lock();
    match stdout.write_all(text.as_bytes()) {
        Ok(()) => None,
        // A closed pipe (e.g. `quintry lex f.q | head`) is not an error.
        Err(err) if err.kind() == std::io::ErrorKind::BrokenPipe => Some(ExitCode::SUCCESS),
        Err(err) => {
            eprintln!("error: cannot write output: {err}");
            Some(ExitCode::from(2))
        }
    }
}

fn report_diagnostics<'a>(src: &str, diagnostics: impl IntoIterator<Item = &'a Diag>) -> bool {
    let index = LineIndex::new(src);
    let mut failed = false;
    for diag in diagnostics {
        failed |= diag.severity == Severity::Error;
        eprintln!(
            "{}[{}]: {} at {}",
            diag.severity.as_str(),
            diag.code,
            diag.message,
            index.render_span(src, diag.span)
        );
        for note in &diag.notes {
            eprintln!("  note: {note}");
        }
    }
    failed
}

/// Reports module-attributed diagnostics; returns true if any was an error.
fn report_sema_diagnostics<'a>(
    sources: &[String],
    modules: &[HirModule],
    diagnostics: impl IntoIterator<Item = &'a SemaDiagnostic>,
) -> bool {
    let mut failed = false;
    for diagnostic in diagnostics {
        failed |= diagnostic.diag.severity == Severity::Error;
        let module = diagnostic.module.0 as usize;
        let source = &sources[module];
        let index = LineIndex::new(source);
        let file = &modules[module].path;
        eprintln!(
            "{}[{}]: {} at {}:{}",
            diagnostic.diag.severity.as_str(),
            diagnostic.diag.code,
            diagnostic.diag.message,
            file,
            index.render_span(source, diagnostic.diag.span)
        );
        for note in &diagnostic.diag.notes {
            eprintln!("  note: {note}");
        }
    }
    failed
}

fn lex_file(path: &str) -> ExitCode {
    let Some(src) = read_source(path) else {
        return ExitCode::from(2);
    };
    let index = LineIndex::new(&src);
    let output = lex(&src);

    let mut rendered = String::new();
    for token in &output.tokens {
        let text = &src[token.span.range()];
        rendered.push_str(&format!(
            "{:<12} {:?} @ {}\n",
            token.kind.name(),
            text,
            index.render_span(&src, token.span)
        ));
    }
    if let Some(code) = print_stdout(&rendered) {
        return code;
    }

    if report_diagnostics(&src, &output.diagnostics) {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

fn parse_file(path: &str) -> ExitCode {
    let Some(src) = read_source(path) else {
        return ExitCode::from(2);
    };
    let lexed = lex(&src);
    let parsed = parse(&src, &lexed.tokens);

    let mut rendered = sexpr(&parsed.program, &src);
    rendered.push('\n');
    if let Some(code) = print_stdout(&rendered) {
        return code;
    }

    let diagnostics = lexed.diagnostics.iter().chain(parsed.diagnostics.iter());
    if report_diagnostics(&src, diagnostics) {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

fn analyze_file(path: &str, show_hir: bool) -> ExitCode {
    let mut provider = FsProvider;
    let output = analyze(Path::new(path), &mut provider);

    if show_hir {
        let mut rendered = output.hir.sexpr(&output.sources);
        rendered.push('\n');
        if let Some(code) = print_stdout(&rendered) {
            return code;
        }
    }

    if report_sema_diagnostics(&output.sources, &output.hir.modules, &output.diagnostics) {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

fn mir_file(path: &str) -> ExitCode {
    let mut provider = FsProvider;
    let output = analyze(Path::new(path), &mut provider);
    let lowered = lower(&output.hir);

    let mut rendered = lowered.program.text();
    rendered.push('\n');
    if let Some(code) = print_stdout(&rendered) {
        return code;
    }

    let mut failed =
        report_sema_diagnostics(&output.sources, &output.hir.modules, &output.diagnostics);
    failed |= report_sema_diagnostics(&output.sources, &output.hir.modules, &lowered.diagnostics);
    if !failed && let Err(errors) = validate(&lowered.program) {
        for error in errors {
            eprintln!("error[E0402]: MIR validation failed: {error}");
        }
        failed = true;
    }

    if failed {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

fn run_file(path: &str, trace: bool) -> ExitCode {
    let mut provider = FsProvider;
    let output = analyze(Path::new(path), &mut provider);
    let lowered = lower(&output.hir);

    let mut failed =
        report_sema_diagnostics(&output.sources, &output.hir.modules, &output.diagnostics);
    failed |= report_sema_diagnostics(&output.sources, &output.hir.modules, &lowered.diagnostics);
    if failed {
        return ExitCode::FAILURE;
    }

    let validated = match validate(&lowered.program) {
        Ok(program) => program,
        Err(errors) => {
            for error in errors {
                eprintln!("error[E0402]: MIR validation failed: {error}");
            }
            return ExitCode::FAILURE;
        }
    };

    let config = InterpreterConfig {
        trace,
        ..InterpreterConfig::default()
    };
    let result = interpret(validated, config);
    report_execution(&result, &output.hir.modules, &output.sources)
}

fn report_execution(
    result: &ExecutionResult,
    modules: &[HirModule],
    sources: &[String],
) -> ExitCode {
    for line in &result.trace {
        eprintln!("{line}");
    }
    match &result.value {
        Ok(value) => {
            if *value != Value::Unit
                && let Some(code) = print_stdout(&format!("{value}\n"))
            {
                return code;
            }
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("{}", render_runtime_error(error, modules, sources));
            ExitCode::FAILURE
        }
    }
}

fn render_runtime_error(error: &RuntimeError, modules: &[HirModule], sources: &[String]) -> String {
    let mut text = format!("error: {error}");
    if let (Some(file), Some(span)) = (&error.file, error.span) {
        match modules.iter().position(|module| &module.path == file) {
            Some(index) => {
                let source = &sources[index];
                let index = LineIndex::new(source);
                text.push_str(&format!(" at {file}:{}", index.render_span(source, span)));
            }
            None => text.push_str(&format!(" at {file}")),
        }
    }
    text
}
