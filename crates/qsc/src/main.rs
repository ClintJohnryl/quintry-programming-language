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
use std::path::{Path, PathBuf};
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
use qsc::project::ProjectConfig;
use qsc::qre;
use qsc::sema::mono::{MonoLimits, monomorphize};
use qsc::sema::{SemaDiagnostic, SemaOutput, SourceProvider, analyze};

const USAGE: &str = "usage: quintry <command> [options] <file>
       run `quintry --help` for the command list";

const HELP: &str = "\
Quintry compiler and runner

Usage:
  quintry <command> [options] <file>

Commands:
  new <dir>                            create a project (quintry.toml + src/main.q)
  check [--explain] <file-or-project>   type-check without executing
  build <file-or-project>              compile and write a build artifact
  run [--engine interpreter|cranelift] [--trace] <file-or-project>
                                       compile and execute a program
  lex <file>                           print the token stream
  parse <file>                         print the AST
  hir <file>                           print typed HIR (development)
  mir <file>                           print MIR (development)
  codegen <file>                       print Cranelift IR (development)

Options:
  -h, --help                           show this help
  -V, --version                        show the version

Examples:
  quintry new hello
  quintry check hello
  quintry run hello
  quintry check --explain hello/src/main.q
";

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
    let Some((command, rest)) = args.split_first() else {
        eprintln!("{USAGE}");
        return ExitCode::from(2);
    };
    match command.as_str() {
        "-h" | "--help" | "help" => {
            print!("{HELP}");
            ExitCode::SUCCESS
        }
        "-V" | "--version" | "version" => {
            println!("quintry {}", env!("CARGO_PKG_VERSION"));
            ExitCode::SUCCESS
        }
        "new" => new_command(rest),
        "check" => check_command(rest),
        "build" => build_command(rest),
        "run" => run_command(rest),
        "lex" => single_file(rest, lex_file),
        "parse" => single_file(rest, parse_file),
        "hir" => single_file(rest, |file| analyze_file(file, true, false)),
        "mir" => single_file(rest, mir_file),
        "codegen" => single_file(rest, codegen_file),
        other => {
            eprintln!("error: unknown command `{other}`\n{USAGE}");
            ExitCode::from(2)
        }
    }
}

/// Dispatches a command that takes exactly one file argument.
fn single_file(args: &[String], action: fn(&str) -> ExitCode) -> ExitCode {
    match args {
        [file] => action(file),
        [] => {
            eprintln!("error: no input file\n{USAGE}");
            ExitCode::from(2)
        }
        _ => {
            eprintln!("error: unexpected argument `{}`", args[1]);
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

    let Some(argument) = file else {
        eprintln!("error: no input file\n{USAGE}");
        return ExitCode::from(2);
    };
    match resolve_input(argument) {
        Ok(input) => run_file(&input.entry.to_string_lossy(), trace, engine),
        Err(message) => {
            eprintln!("error: {message}");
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
        Some(argument) => match resolve_input(argument) {
            Ok(input) => analyze_file(&input.entry.to_string_lossy(), false, explain),
            Err(message) => {
                eprintln!("error: {message}");
                ExitCode::from(2)
            }
        },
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
    for obligation in &output.contracts {
        let module = obligation.module.0 as usize;
        match (output.sources.get(module), output.hir.modules.get(module)) {
            (Some(source), Some(module)) => {
                let explanation = qre::explain_contract(obligation, source, &module.path);
                eprint!("{}", explanation.render());
            }
            _ => eprintln!(
                "explanation unavailable for contract on `{}`: unknown module",
                obligation.function
            ),
        }
    }
}

// ---------------------------------------------------------------------------
// Projects
// ---------------------------------------------------------------------------

/// A resolved command input: the source file plus where build artifacts go.
struct Input {
    entry: PathBuf,
    build_root: PathBuf,
}

/// Accepts a source file, a project directory (containing `quintry.toml`), or
/// the manifest itself.
fn resolve_input(argument: &str) -> Result<Input, String> {
    let path = Path::new(argument);
    let manifest = if path.is_dir() {
        Some(path.join("quintry.toml"))
    } else if path.file_name().is_some_and(|name| name == "quintry.toml") {
        Some(path.to_path_buf())
    } else {
        None
    };
    match manifest {
        Some(manifest) => {
            let root = manifest.parent().unwrap_or(Path::new(".")).to_path_buf();
            let config = ProjectConfig::load(&manifest)?;
            Ok(Input {
                entry: root.join(&config.entry),
                build_root: root.join("build"),
            })
        }
        // Plain file: unchanged behavior (`build/` in the working directory).
        None => Ok(Input {
            entry: path.to_path_buf(),
            build_root: PathBuf::from("build"),
        }),
    }
}

fn new_command(args: &[String]) -> ExitCode {
    let [target] = args else {
        eprintln!("error: expected exactly one project directory\n{USAGE}");
        return ExitCode::from(2);
    };
    match create_project(Path::new(target)) {
        Ok(created) => {
            println!("created project `{}`", created.display());
            println!("  {}", created.join("quintry.toml").display());
            println!("  {}", created.join("src/main.q").display());
            println!("next: quintry run {}", created.display());
            ExitCode::SUCCESS
        }
        Err(message) => {
            eprintln!("error: {message}");
            ExitCode::from(1)
        }
    }
}

fn create_project(target: &Path) -> Result<PathBuf, String> {
    let name = target
        .file_name()
        .and_then(|name| name.to_str())
        .ok_or_else(|| format!("invalid project path `{}`", target.display()))?;
    validate_project_name(name)?;
    if target.exists() {
        return Err(format!("`{}` already exists", target.display()));
    }

    let result = (|| -> Result<(), String> {
        let source_dir = target.join("src");
        std::fs::create_dir_all(&source_dir)
            .map_err(|error| format!("cannot create `{}`: {error}", source_dir.display()))?;
        let manifest = format!(
            "[project]\nname = \"{name}\"\nversion = \"{}\"\nentry = \"src/main.q\"\n",
            ProjectConfig::DEFAULT_VERSION
        );
        std::fs::write(target.join("quintry.toml"), manifest)
            .map_err(|error| format!("cannot write quintry.toml: {error}"))?;
        std::fs::write(source_dir.join("main.q"), starter_program(name))
            .map_err(|error| format!("cannot write src/main.q: {error}"))
    })();

    match result {
        Ok(()) => Ok(target.to_path_buf()),
        Err(message) => {
            // Do not leave a half-created project behind.
            let _ = std::fs::remove_dir_all(target);
            Err(message)
        }
    }
}

/// A conservative, portable directory name: no separators, no `.`/`..`, no
/// Windows-reserved device names, no trailing dot or space.
fn validate_project_name(name: &str) -> Result<(), String> {
    if name.is_empty() {
        return Err("the project name must not be empty".to_string());
    }
    if name == "." || name == ".." {
        return Err(format!("`{name}` is not a valid project name"));
    }
    let starts_well = name
        .chars()
        .next()
        .is_some_and(|c| c.is_ascii_alphanumeric() || c == '_');
    if !starts_well {
        return Err(format!(
            "the project name `{name}` must start with a letter, digit or `_`"
        ));
    }
    if let Some(bad) = name
        .chars()
        .find(|c| !(c.is_ascii_alphanumeric() || *c == '_' || *c == '-'))
    {
        return Err(format!(
            "the project name `{name}` contains `{bad}`; use letters, digits, `_` or `-`"
        ));
    }
    if name.ends_with('.') || name.ends_with(' ') {
        return Err(format!(
            "the project name `{name}` must not end with `.` or a space"
        ));
    }
    const RESERVED: &[&str] = &[
        "con", "prn", "aux", "nul", "com1", "com2", "com3", "com4", "com5", "com6", "com7", "com8",
        "com9", "lpt1", "lpt2", "lpt3", "lpt4", "lpt5", "lpt6", "lpt7", "lpt8", "lpt9",
    ];
    let stem = name.split('.').next().unwrap_or(name).to_ascii_lowercase();
    if RESERVED.contains(&stem.as_str()) {
        return Err(format!("the project name `{name}` is reserved on Windows"));
    }
    Ok(())
}

fn starter_program(name: &str) -> String {
    format!(
        "fn greet(name: Text) -> Text {{\n    \"Hello, \" + name + \"!\"\n}}\n\nfn main() {{\n    println(greet(\"{name}\"));\n}}\n"
    )
}

fn build_command(args: &[String]) -> ExitCode {
    let [argument] = args else {
        eprintln!("error: expected exactly one file or project\n{USAGE}");
        return ExitCode::from(2);
    };
    let input = match resolve_input(argument) {
        Ok(input) => input,
        Err(message) => {
            eprintln!("error: {message}");
            return ExitCode::from(2);
        }
    };
    let entry = input.entry.to_string_lossy().into_owned();
    let stem = Path::new(&entry)
        .file_stem()
        .and_then(|stem| stem.to_str())
        .unwrap_or("program")
        .to_string();
    let build_root = input.build_root;
    with_validated_mir(&entry, move |output, validated| {
        let compiled = match codegen::aot::compile_object(validated) {
            Ok(compiled) => compiled,
            Err(errors) => {
                report_codegen_errors(&output.sources, &output.hir.modules, &errors);
                return ExitCode::FAILURE;
            }
        };
        if let Err(error) = std::fs::create_dir_all(&build_root) {
            eprintln!("error: cannot create `{}`: {error}", build_root.display());
            return ExitCode::FAILURE;
        }
        let object = build_root.join(format!("{stem}.o"));
        if let Err(error) = std::fs::write(&object, &compiled.object) {
            eprintln!("error: cannot write `{}`: {error}", object.display());
            return ExitCode::FAILURE;
        }
        let executable = build_root.join(executable_name(&stem));
        match link_program(&object, &executable) {
            Ok(()) => {
                println!("built {}", executable.display());
                ExitCode::SUCCESS
            }
            Err(message) => {
                eprintln!("error: {message}");
                ExitCode::FAILURE
            }
        }
    })
}

/// Platform executable name for a build artifact.
fn executable_name(stem: &str) -> String {
    if cfg!(windows) {
        format!("{stem}.exe")
    } else {
        stem.to_string()
    }
}

/// The runtime static library shipped next to the compiler (or `QUINTRY_RT`).
fn runtime_archive() -> Result<PathBuf, String> {
    if let Some(path) = std::env::var_os("QUINTRY_RT") {
        let path = PathBuf::from(path);
        if path.is_file() {
            return Ok(path);
        }
        return Err(format!(
            "QUINTRY_RT points to `{}`, which does not exist",
            path.display()
        ));
    }
    let executable = std::env::current_exe()
        .map_err(|error| format!("cannot locate the compiler executable: {error}"))?;
    let directory = executable
        .parent()
        .ok_or_else(|| "the compiler executable has no directory".to_string())?;
    // Packaged layout first: the archive shipped next to the compiler.
    for name in ["libquintry_rt.a", "quintry_rt.lib"] {
        let candidate = directory.join(name);
        if candidate.is_file() {
            return Ok(candidate);
        }
    }
    // Cargo layout: building the compiler as a dependency of itself (cargo
    // run / cargo test in a fresh checkout) places the runtime rlib next to
    // the binary; it contains the same object files and links identically
    // when passed by path.
    let next_to_exe = directory.join("libquintry_rt.rlib");
    if next_to_exe.is_file() {
        return Ok(next_to_exe);
    }
    // Hashed artifacts under deps/ (other Cargo layouts / targets).
    if let Ok(entries) = std::fs::read_dir(directory.join("deps")) {
        let mut candidates: Vec<PathBuf> = entries
            .flatten()
            .map(|entry| entry.path())
            .filter(|path| {
                let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
                (name.starts_with("libquintry_rt") || name.starts_with("quintry_rt"))
                    && (name.ends_with(".a") || name.ends_with(".lib"))
            })
            .collect();
        candidates.sort();
        if let Some(candidate) = candidates.into_iter().next() {
            return Ok(candidate);
        }
    }
    // Per-package artifact directories used by some Cargo versions/layouts:
    // build/quintry-rt/<hash>/out/quintry_rt-<hash>.lib (or .rlib).
    if let Ok(packages) = std::fs::read_dir(directory.join("build").join("quintry-rt")) {
        let mut candidates: Vec<PathBuf> = Vec::new();
        for package in packages.flatten() {
            let out = package.path().join("out");
            if let Ok(entries) = std::fs::read_dir(&out) {
                candidates.extend(entries.flatten().map(|entry| entry.path()));
            }
        }
        candidates.retain(|path| {
            let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
            name.starts_with("quintry_rt") || name.starts_with("libquintry_rt")
        });
        // Prefer the native library (.lib) over the Rust archive (.rlib).
        candidates.sort_by_key(|path| !path.extension().is_some_and(|ext| ext == "lib"));
        if let Some(candidate) = candidates.into_iter().next() {
            return Ok(candidate);
        }
    }
    Err(format!(
        "cannot find the Quintry runtime library next to `{}`; set QUINTRY_RT",
        executable.display()
    ))
}

/// The target triple this compiler installation belongs to, from the Cargo
/// layout (`target/<triple>/<profile>/quintry`). `QUINTRY_TARGET` overrides it.
fn detected_target() -> Option<String> {
    if let Ok(target) = std::env::var("QUINTRY_TARGET") {
        return Some(target);
    }
    let executable = std::env::current_exe().ok()?;
    let directory = executable.parent()?;
    // Distribution layout first: quintry-<version>-<triple>/quintry. Archive
    // names drop the redundant `-unknown-` component (x86_64-linux-musl);
    // map it back to the real triple (x86_64-unknown-linux-musl).
    if let Some(name) = directory.file_name().and_then(|n| n.to_str())
        && let Some(rest) = name.strip_prefix("quintry-")
        && let Some((_, triple)) = rest.split_once('-')
    {
        let restored = restore_unknown_component(triple);
        if is_triple_like(&restored) {
            return Some(restored);
        }
    }
    // Cargo layout: target/<triple>/<profile>/quintry. Require the literal
    // `target` directory so an arbitrary dashed directory name (an extraction
    // folder, say) can never be mistaken for a triple.
    if directory
        .parent()
        .and_then(|p| p.parent())
        .and_then(|p| p.file_name())
        .is_some_and(|n| n == "target")
        && let Some(triple) = directory
            .parent()
            .and_then(|p| p.file_name())
            .and_then(|n| n.to_str())
        && is_triple_like(triple)
    {
        return Some(triple.to_string());
    }
    None
}

/// Maps a distribution display triple (`x86_64-linux-musl`) back to the real
/// Rust triple (`x86_64-unknown-linux-musl`); other inputs are unchanged.
fn restore_unknown_component(triple: &str) -> String {
    let parts: Vec<&str> = triple.split('-').collect();
    if parts.len() >= 3 && parts[1] == "linux" {
        let mut restored = Vec::with_capacity(parts.len() + 1);
        restored.push(parts[0]);
        restored.push("unknown");
        restored.extend(&parts[1..]);
        restored.join("-")
    } else {
        triple.to_string()
    }
}

/// Whether `text` looks like a target triple: a known architecture followed
/// by at least two more `-`-separated components.
fn is_triple_like(text: &str) -> bool {
    let mut parts = text.split('-');
    let Some(arch) = parts.next() else {
        return false;
    };
    const ARCHES: &[&str] = &[
        "x86_64",
        "aarch64",
        "i686",
        "i586",
        "riscv64",
        "riscv32",
        "arm",
        "armv7",
        "thumbv7em",
        "thumbv7m",
        "thumbv6m",
        "powerpc64",
        "powerpc64le",
        "s390x",
        "loongarch64",
    ];
    ARCHES.contains(&arch) && parts.count() >= 2
}

fn in_path(program: &str) -> bool {
    std::env::var_os("PATH").is_some_and(|paths| {
        std::env::split_paths(&paths).any(|directory| directory.join(program).is_file())
    })
}

/// The real C entry point for an AOT executable: it calls the generated
/// `quintry_main` and exits with its code.
const MAIN_SHIM: &str = "\
unsafe extern \"C\" {
    fn quintry_main() -> i32;
}

fn main() {
    // SAFETY: `quintry_main` is generated and linked into this executable.
    let code = unsafe { quintry_main() };
    std::process::exit(code);
}
";

/// Finds the Windows resource compiler (`rc.exe`): `$RC`, then `PATH`, then
/// the Windows Kits layout. Used only to embed the program icon.
#[cfg(windows)]
fn find_rc() -> Option<PathBuf> {
    if let Ok(rc) = std::env::var("RC") {
        let candidate = PathBuf::from(rc);
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    if let Ok(paths) = std::env::var("PATH") {
        for directory in std::env::split_paths(&paths) {
            let candidate = directory.join("rc.exe");
            if candidate.is_file() {
                return Some(candidate);
            }
        }
    }
    if let Ok(entries) = std::fs::read_dir(r"C:\Program Files (x86)\Windows Kits\10\bin") {
        for entry in entries.flatten() {
            let candidate = entry.path().join("x64").join("rc.exe");
            if candidate.is_file() {
                return Some(candidate);
            }
        }
    }
    None
}

/// Links the generated object with the Quintry runtime into an executable.
///
/// `rustc` drives the link so the platform CRT/libc details are exactly those
/// of the host toolchain; the object and runtime archive are passed as native
/// inputs. A Rust toolchain is therefore required by `build` in this release
/// (documented in RELEASE_1_0.md).
fn link_program(object: &Path, output: &Path) -> Result<(), String> {
    let archive = runtime_archive()?;
    let work = object
        .parent()
        .ok_or_else(|| "the object file has no directory".to_string())?;
    let shim = work.join("_quintry_main.rs");
    std::fs::write(&shim, MAIN_SHIM)
        .map_err(|error| format!("cannot write `{}`: {error}", shim.display()))?;

    // On Windows, embed the Quintry icon into the produced program when the
    // resource compiler and the shipped .ico are available (best effort: the
    // executable is fully functional without it).
    #[allow(unused_mut)]
    let mut icon_resource: Option<PathBuf> = None;
    #[cfg(windows)]
    if let Some(rc) = find_rc() {
        let icon = archive
            .parent()
            .map(|directory| directory.join("quintry.ico"))
            .filter(|path| path.is_file());
        if let Some(icon) = icon {
            let rc_file = work.join("_quintry_icon.rc");
            let resource = work.join("_quintry_icon.res");
            if std::fs::write(
                &rc_file,
                format!(
                    "1 ICON \"{}\"\n",
                    icon.display().to_string().replace('\\', "/")
                ),
            )
            .is_ok()
                && std::process::Command::new(&rc)
                    .args([
                        "/nologo",
                        "/fo",
                        &resource.to_string_lossy(),
                        &rc_file.to_string_lossy(),
                    ])
                    .status()
                    .is_ok_and(|status| status.success())
            {
                icon_resource = Some(resource);
            }
        }
    }

    let mut command = std::process::Command::new("rustc");
    command
        .arg("--edition")
        .arg("2024")
        .arg(&shim)
        .arg("-C")
        .arg(format!("link-arg={}", object.display()))
        // After the object, so the archive resolves its symbols.
        .arg("-C")
        .arg(format!("link-arg={}", archive.display()))
        .arg("-o")
        .arg(output)
        .arg("-C")
        .arg("debuginfo=0");
    if let Some(resource) = &icon_resource {
        command
            .arg("-C")
            .arg(format!("link-arg={}", resource.display()));
    }
    if let Some(target) = detected_target() {
        command.arg("--target").arg(target);
    }
    if !cfg!(windows) && !in_path("cc") {
        // No C toolchain: use the rustup-shipped lld and self-contained CRTs.
        command
            .arg("-C")
            .arg("linker=rust-lld")
            .arg("-C")
            .arg("link-self-contained=yes");
    }

    let result = command
        .output()
        .map_err(|error| format!("cannot run rustc: {error}"))?;
    if result.status.success() {
        // The shim is an intermediate, not a build artifact.
        let _ = std::fs::remove_file(&shim);
        Ok(())
    } else {
        Err(format!(
            "linking `{}` failed:\n{}",
            output.display(),
            String::from_utf8_lossy(&result.stderr)
        ))
    }
}
