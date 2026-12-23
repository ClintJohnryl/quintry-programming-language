#![forbid(unsafe_code)]

//! `quintry` - command-line driver for the Quintry compiler.
//!
//! Commands:
//!   quintry lex <file>      print the token stream of a file
//!   quintry parse <file>    print the AST and diagnostics of a file
//!   quintry check <file>    run semantic analysis and print diagnostics
//!   quintry hir <file>      print the typed HIR and diagnostics (development)
//!   quintry mir <file>      print the lowered MIR and diagnostics
//!   quintry codegen <file>  print the generated Cranelift IR
//!   quintry run <file>      validate and execute (interpreter by default)

use std::io::Write;
use std::path::Path;
use std::process::ExitCode;

use qsc::ast::sexpr;
use qsc::codegen::{self, CodegenError};
use qsc::diag::{Diag, LineIndex, Severity};
use qsc::hir::HirModule;
use qsc::lexer::lex;
use qsc::mir::interp::{InterpreterConfig, RuntimeError, Value, interpret};
use qsc::mir::lower::lower;
use qsc::mir::ownership::{OwnershipError, check_borrows, check_ownership};
use qsc::mir::validate::{ValidatedProgram, validate};
use qsc::parser::parse;
use qsc::qre;
use qsc::sema::mono::{MonoLimits, monomorphize};
use qsc::sema::{SemaDiagnostic, SemaOutput, SourceProvider, analyze};

const USAGE: &str = "usage: quintry <lex|parse|check|hir|mir|codegen|run> <file>
       quintry check [--explain] <file>
       quintry run [--engine interpreter|cranelift] [--trace] <file>";

#[derive(Clone, Copy, PartialEq, Eq)]
enum Engine {
    Interpreter,
    Cranelift,
}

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
        [cmd, rest @ ..] if cmd.as_str() == "check" => check_command(rest),
        [cmd, file] if cmd.as_str() == "hir" => analyze_file(file, true, false),
        [cmd, file] if cmd.as_str() == "mir" => mir_file(file),
        [cmd, file] if cmd.as_str() == "codegen" => codegen_file(file),
        [cmd, rest @ ..] if cmd.as_str() == "run" => run_command(rest),
        _ => {
            eprintln!("{USAGE}");
            ExitCode::from(2)
        }
    }
}

fn run_command(args: &[String]) -> ExitCode {
    let mut trace = false;
    let mut engine = Engine::Interpreter;
    let mut file: Option<&str> = None;

    let mut index = 0;
    while index < args.len() {
        match args[index].as_str() {
            "--trace" => trace = true,
            "--engine" => {
                index += 1;
                match args.get(index).map(String::as_str) {
                    Some("interpreter") => engine = Engine::Interpreter,
                    Some("cranelift") => engine = Engine::Cranelift,
                    Some(other) => {
                        eprintln!(
                            "error: unknown engine `{other}` (expected `interpreter` or `cranelift`)"
                        );
                        return ExitCode::from(2);
                    }
                    None => {
                        eprintln!("error: `--engine` needs a value");
                        return ExitCode::from(2);
                    }
                }
            }
            other if file.is_none() => file = Some(other),
            other => {
                eprintln!("error: unexpected argument `{other}`");
                return ExitCode::from(2);
            }
        }
        index += 1;
    }

    let Some(file) = file else {
        eprintln!("error: no input file\n{USAGE}");
        return ExitCode::from(2);
    };
    run_file(file, trace, engine)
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

/// Reports ownership diagnostics; returns true if any was reported.
fn report_ownership_errors(
    sources: &[String],
    modules: &[HirModule],
    errors: &[OwnershipError],
) -> bool {
    for error in errors {
        match modules.iter().position(|module| module.path == error.file) {
            Some(index) => {
                let source = &sources[index];
                let line_index = LineIndex::new(source);
                eprintln!(
                    "error[{}]: {} at {}:{}",
                    error.code,
                    error.message,
                    error.file,
                    line_index.render_span(source, error.span)
                );
                for (span, label) in &error.related {
                    eprintln!(
                        "  note: {label} at {}",
                        line_index.render_span(source, *span)
                    );
                }
            }
            None => eprintln!("error[{}]: {} at {}", error.code, error.message, error.file),
        }
    }
    !errors.is_empty()
}

fn report_codegen_errors(
    sources: &[String],
    modules: &[HirModule],
    errors: &[CodegenError],
) -> bool {
    for error in errors {
        let location = error.file.as_ref().and_then(|file| {
            let index = modules.iter().position(|module| &module.path == file)?;
            let source = &sources[index];
            let line_index = LineIndex::new(source);
            Some(format!(
                "{file}:{}",
                line_index.render_span(source, error.span.unwrap_or_default())
            ))
        });
        match location {
            Some(location) => eprintln!("error[E0501]: {} at {location}", error.message),
            None => eprintln!("error[E0501]: {}", error.message),
        }
    }
    !errors.is_empty()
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

fn analyze_file(path: &str, show_hir: bool, explain: bool) -> ExitCode {
    let mut provider = FsProvider;
    let output = analyze(Path::new(path), &mut provider);

    if show_hir {
        let mut rendered = output.hir.sexpr(&output.sources);
        rendered.push('\n');
        if let Some(code) = print_stdout(&rendered) {
            return code;
        }
    }

    let failed = report_sema_diagnostics(&output.sources, &output.hir.modules, &output.diagnostics);
    if explain {
        print_explanations(&output);
    }
    if failed {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

fn mir_file(path: &str) -> ExitCode {
    let mut provider = FsProvider;
    let output = analyze(Path::new(path), &mut provider);
    let mono = monomorphize(&output.hir, MonoLimits::default());
    let lowered = lower(&mono.program);

    let mut rendered = lowered.program.text();
    rendered.push('\n');
    if let Some(code) = print_stdout(&rendered) {
        return code;
    }

    let mut failed =
        report_sema_diagnostics(&output.sources, &output.hir.modules, &output.diagnostics);
    failed |= report_sema_diagnostics(&output.sources, &output.hir.modules, &mono.diagnostics);
    failed |= report_sema_diagnostics(&output.sources, &output.hir.modules, &lowered.diagnostics);
    if !failed && let Err(errors) = validate(&lowered.program) {
        for error in errors {
            eprintln!("error[E0402]: MIR validation failed: {error}");
        }
        failed = true;
    }
    if !failed {
        let ownership = check_ownership(&lowered.program);
        failed |= report_ownership_errors(&output.sources, &output.hir.modules, &ownership);
    }
    if !failed {
        let borrows = check_borrows(&lowered.program);
        failed |= report_ownership_errors(&output.sources, &output.hir.modules, &borrows);
    }

    if failed {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

/// Runs semantic analysis, lowering and validation; the action only runs on a
/// fully valid program.
fn with_validated_mir(
    path: &str,
    action: impl FnOnce(&SemaOutput, ValidatedProgram<'_>) -> ExitCode,
) -> ExitCode {
    let mut provider = FsProvider;
    let output = analyze(Path::new(path), &mut provider);
    let mono = monomorphize(&output.hir, MonoLimits::default());
    let lowered = lower(&mono.program);

    let mut failed =
        report_sema_diagnostics(&output.sources, &output.hir.modules, &output.diagnostics);
    failed |= report_sema_diagnostics(&output.sources, &output.hir.modules, &mono.diagnostics);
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

    let ownership = check_ownership(&lowered.program);
    if report_ownership_errors(&output.sources, &output.hir.modules, &ownership) {
        return ExitCode::FAILURE;
    }
    let borrows = check_borrows(&lowered.program);
    if report_ownership_errors(&output.sources, &output.hir.modules, &borrows) {
        return ExitCode::FAILURE;
    }

    action(&output, validated)
}

fn codegen_file(path: &str) -> ExitCode {
    with_validated_mir(path, |output, validated| {
        let compiled = codegen::cranelift::compile(validated);
        if let Some(code) = print_stdout(&compiled.clif) {
            return code;
        }
        match compiled.result {
            Ok(_) => ExitCode::SUCCESS,
            Err(errors) => {
                report_codegen_errors(&output.sources, &output.hir.modules, &errors);
                ExitCode::FAILURE
            }
        }
    })
}

fn run_file(path: &str, trace: bool, engine: Engine) -> ExitCode {
    with_validated_mir(path, |output, validated| match engine {
        Engine::Interpreter => {
            let config = InterpreterConfig {
                trace,
                ..InterpreterConfig::default()
            };
            let result = interpret(validated, config);
            report_outcome(
                &result.value,
                &result.trace,
                &output.hir.modules,
                &output.sources,
            )
        }
        Engine::Cranelift => {
            let compiled = codegen::cranelift::compile(validated);
            if trace && let Some(code) = print_stdout(&compiled.clif) {
                return code;
            }
            match compiled.result {
                Ok(program) => {
                    let value = program.run();
                    report_outcome(&value, &[], &output.hir.modules, &output.sources)
                }
                Err(errors) => {
                    report_codegen_errors(&output.sources, &output.hir.modules, &errors);
                    ExitCode::FAILURE
                }
            }
        }
    })
}

fn report_outcome(
    value: &Result<Value, RuntimeError>,
    trace: &[String],
    modules: &[HirModule],
    sources: &[String],
) -> ExitCode {
    for line in trace {
        eprintln!("{line}");
    }
    match value {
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

/// `quintry check [--explain] <file>`: the flag may appear before or after the
/// file. Without it the command behaves exactly like plain `quintry check`.
fn check_command(args: &[String]) -> ExitCode {
    let mut explain = false;
    let mut file: Option<&str> = None;
    for arg in args {
        match arg.as_str() {
            "--explain" => explain = true,
            other if other.starts_with("--") => {
                eprintln!("error: unknown option `{other}`\n{USAGE}");
                return ExitCode::from(2);
            }
            other if file.is_none() => file = Some(other),
            other => {
                eprintln!("error: unexpected argument `{other}`");
                return ExitCode::from(2);
            }
        }
    }
    match file {
        Some(file) => analyze_file(file, false, explain),
        None => {
            eprintln!("error: no input file\n{USAGE}");
            ExitCode::from(2)
        }
    }
}

/// Renders one explanation per theorem report. Explanations are diagnostics
/// (stderr), so stdout stays unchanged; they never alter exit codes or statuses.
fn print_explanations(output: &SemaOutput) {
    for theorem in &output.theorems {
        let module = theorem.module.0 as usize;
        match (output.sources.get(module), output.hir.modules.get(module)) {
            (Some(source), Some(module)) => {
                let explanation = qre::explain(theorem, source, &module.path);
                eprint!("{}", explanation.render());
            }
            // Reports always carry a valid module id; stay graceful if not.
            _ => eprintln!(
                "explanation unavailable for theorem `{}`: unknown module",
                theorem.name
            ),
        }
    }
}
