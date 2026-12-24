<p align="center">
  <img src="assets/logo.png" alt="Quintry logo" width="180">
</p>

# Quintry

A programming language for AI-assisted software development: human-readable, machine-verifiable, and built for fast iteration.

> Status: pre-1.0 release preparation. See [docs/RELEASE_1_0.md](docs/RELEASE_1_0.md) for the release plan and [docs/PLAN.md](docs/PLAN.md) for the progress log.

## What is Quintry?

Quintry combines:

- a statically typed, ownership-based systems language (performance-first),
- a small trusted proof kernel (**QPT**) for formal verification,
- a reasoning engine (**QRE**) that explains verification failures in machine-readable form.

Guiding principle:

> The AI proposes. The compiler analyzes. The verifier checks. The reasoning engine explains. The human remains in control.

QRE only explains what QPT decided: it never authorizes a proof or changes a
theorem's status (`VERIFIED`, `INVALID` or `UNPROVEN`).

## Documents

- [Getting started](docs/GETTING_STARTED.md)
- [Engineering specification](docs/SPEC.md)
- [Grammar v0.1](docs/GRAMMAR.md)
- [Native representation](docs/REPRESENTATION.md)
- [Implementation plan](docs/PLAN.md)
- [Roadmap to the four defining characteristics](docs/ROADMAP.md)
- [1.0 release plan](docs/RELEASE_1_0.md)
- [Design sketch](docs/DESIGN.md)

## Usage

```sh
quintry --help                     # every command and option
quintry --version                  # version from Cargo metadata
quintry new hello                  # quintry.toml + src/main.q
quintry check hello                # type-check a project (or a file)
quintry check --explain hello      # ... plus QRE explanations
quintry run hello                 # compile + execute (interpreter)
quintry run --engine cranelift hello
quintry build hello               # native executable in build/

quintry lex path/to/file.q         # token stream
quintry parse path/to/file.q       # AST + diagnostics
quintry hir path/to/file.q         # typed HIR (development)
quintry mir path/to/file.q         # lowered MIR
quintry codegen path/to/file.q     # generated Cranelift IR
quintry run --trace path/to/file.q
```

`check`, `build` and `run` accept a project directory, a `quintry.toml`, or a
single source file. See [Getting started](docs/GETTING_STARTED.md).

### Standalone executables

`quintry build <file-or-project>` compiles through the same MIR and Cranelift
backend and writes a native executable to `build/` (`<stem>` on Linux,
`<stem>.exe` on Windows). The final link is driven by `rustc`, so a Rust
toolchain is required on the machine doing the build; the compiled program
itself is standalone and needs nothing but the platform C runtime.

## Install

`scripts/package.sh` builds a release compiler and writes downloadable archives
to `dist/`:

```sh
./scripts/package.sh
tar -xzf dist/quintry-1.0.0-x86_64-linux-musl.tar.gz
install -m 755 quintry-1.0.0-x86_64-linux-musl/quintry ~/.local/bin/quintry
quintry run program.q
```

- On this Linux machine the archive contains a **static** `x86_64` Linux binary
  (musl): it runs on any x86_64 Linux without a C toolchain.
- On Windows, run `scripts\package-windows.bat` (needs the Rust MSVC toolchain
  and Visual Studio Build Tools with the C++ workload). It produces
  `dist\quintry-windows-x86_64.zip` containing `quintry.exe`, built with the
  static C runtime so no Visual C++ redistributable is needed.
- macOS is **not supported in 1.0**: it has not been built or tested. It may
  work, but there is no evidence, so it is not in the support matrix.
- The archives in `dist/` are meant to be attached to a release page once the
  repository has a remote. Nothing is uploaded automatically.

## Ergonomic syntax

Concise surface forms over the existing constructs (all zero-cost):

```q
for i in 0..10 { total += i; };   // end bound evaluated once
loop { if done { break; }; };      // while true
if let Some(x) = option { use(x); } else { fallback(); };
while let Some(x) = next() { use(x); };
x += 1;                           // += -= *= /= %=
print(x); println(true);          // output (Int, Bool, Text)
print("hello " + name);           // Text is UTF-8, owned, not Copy
```

They desugar before MIR, so type checking, ownership, borrowing and native
code generation are unchanged. Details in [GRAMMAR.md](docs/GRAMMAR.md) §12
and [DESIGN.md](docs/DESIGN.md) §18.

## Contracts

Functions can state preconditions and postconditions; QPT decides whether the
postcondition follows and QRE explains the outcome:

```q
fn divide(a: Int, b: Int) -> Int
    requires b != 0
    ensures result * b + a % b == a
{
    a / b
}
```

`quintry check --explain file.q` shows each obligation with its status
(`VERIFIED`, `INVALID` or `UNPROVEN`). Calls to contracted functions are
checked too: the callee's preconditions are substituted with the actual
arguments and verified under the caller's branch and loop facts. `INVALID`
requires a QPT-accepted refutation; a rejected proof attempt remains
`UNPROVEN`. Reasoning is propositional for now: arithmetic conditions are
reported `UNPROVEN`, never assumed true.

## License

Licensed under the Apache License, Version 2.0. See [LICENSE](LICENSE).
Copyright 2026 Clint Johnryl Henon Dagno.

## Development environment

Requires:

- Rust (stable) via `rustup`
- a C toolchain (`cc`, `ld`) for linking native binaries

```sh
rustup toolchain install stable
# Debian/Ubuntu:
sudo apt-get install build-essential
```

On this machine no C toolchain is installed yet, so builds use the
self-contained `x86_64-unknown-linux-musl` target with `rust-lld`
(see `.cargo/config.toml`). Install `build-essential` and remove the
`[build]` section to switch back to native builds.

## Continuous integration

`.github/workflows/ci.yml` runs on every push to `main` and every pull request:

- **Linux x86_64:** `cargo fmt --all -- --check`, `cargo clippy --workspace
  --all-targets -- -D warnings`, `cargo test --workspace`, then a static-musl
  release build, packaging and artifact upload.
- **Windows x86_64:** `cargo test --workspace`, then a static-CRT release build,
  packaging and artifact upload.

The workflows override the repository's musl default with `CARGO_BUILD_TARGET`
so each runner uses its native toolchain. Nothing uses `continue-on-error`.
