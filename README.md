# Quintry

A programming language for AI-assisted software development: human-readable, machine-verifiable, and built for fast iteration.

> Status: milestone 11 - QRE explanation engine. See [docs/PLAN.md](docs/PLAN.md) for the progress log.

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

- [Engineering specification](docs/SPEC.md)
- [Grammar v0.1](docs/GRAMMAR.md)
- [Native representation](docs/REPRESENTATION.md)
- [Implementation plan](docs/PLAN.md)
- [Design sketch](docs/DESIGN.md)

## Usage

```sh
cargo run -- lex path/to/file.q     # token stream
cargo run -- parse path/to/file.q   # AST + diagnostics
cargo run -- check path/to/file.q   # semantic analysis
cargo run -- check --explain path/to/file.q # ... plus QRE explanations
cargo run -- hir path/to/file.q     # typed HIR (development)
cargo run -- mir path/to/file.q     # lowered MIR
cargo run -- run path/to/file.q     # validate + execute
cargo run -- run --trace path/to/file.q
cargo run -- codegen path/to/file.q # generated Cranelift IR
cargo run -- run --engine cranelift path/to/file.q
```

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
