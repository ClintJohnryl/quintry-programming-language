# Changelog

All notable changes to Quintry are documented here. This project follows the
compatibility policy in [docs/RELEASE_1_0.md](docs/RELEASE_1_0.md): before
1.0.0, breaking changes are allowed with a changelog entry; at 1.0.0,
documented syntax and semantics are stable within 1.x.

## [1.0.0] - 2026-12-24

First stable release.

Supported platforms: Linux x86_64 and Windows x86_64. macOS is **not**
officially supported in 1.0.0 (unvalidated). GitHub Actions has not yet
executed for this release (no remote was configured; the limitation was
accepted by the project owner). The Windows full test suite has not been
executed under MSVC; Windows was validated by manual release builds and
packaged-binary runs.

Install: extract the archive for your platform, put `quintry` on your PATH,
and keep `libquintry_rt.a` / `quintry_rt.lib` next to it (required by
`quintry build`). Verify downloads against `SHA256SUMS.txt`:
`sha256sum -c SHA256SUMS.txt` (Linux) or `Get-FileHash` (Windows).

Known limitations: verification is propositional (no arithmetic/equality
theories, no quantifiers or induction); no collections library; the Text
arena does not reclaim memory mid-run; `quintry build` needs a Rust toolchain
for the final link.

### License

- Quintry is licensed under the Apache License 2.0 (owner-approved
  2026-12-24); see LICENSE.

### Language

- Ergonomic syntax: `for` over integer ranges (`a..b`, `a..=b`), `loop`,
  `if let`, `while let`, compound assignment (`+= -= *= /= %=`). `for`, `in`
  and `loop` are reserved keywords.
- Output statements `print`/`println` for `Int`, `Bool` and `Text`.
- Native `Text`: UTF-8 literals, concatenation (`+`), content equality,
  printing, function arguments/returns, aggregate fields, `main -> Text`.
- String interpolation (`{name}`, `{name.field}`, `{{`/`}}` escapes) and
  `to_string(Int|Bool|Text)`.
- Program input: `input() -> Text` (EOF yields empty text).
- Contracts: multiple `requires`/`ensures` clauses, post-only `result`,
  purity checks (`E1008`).

### Verification

- Contract obligations verified by QPT with statuses `VERIFIED` / `INVALID` /
  `UNPROVEN`. `INVALID` requires a kernel-accepted refutation; a rejected
  proof attempt remains `UNPROVEN`.
- Call-site precondition obligations with argument substitution and
  flow-sensitive caller facts (`E1009` refuted, `W0303` unproven).
- QRE explanations for theorems and contracts (`quintry check --explain`).

### Compiler and runtime

- Interpreter and Cranelift JIT with differential testing.
- Standalone executables: `quintry build` emits a native binary through a
  `cranelift-object` backend and a `rustc`-driven final link against the
  shipped `quintry-rt` runtime archive.
- Fixed: inclusive `for` ranges at `Int::MAX` no longer overflow; the
  monomorphization instance limit counts only generic instantiations.

### CLI and projects

- `quintry --help`, `--version`, `new` (project scaffolding with
  `quintry.toml`), project-aware `check`/`build`/`run`.

### Known limitations

See [docs/RELEASE_1_0.md](docs/RELEASE_1_0.md) §1 and the risk register. In
short: propositional verification only (no arithmetic theory), no collections,
Text arena does not reclaim mid-run, `build` needs a Rust toolchain for the
final link, and macOS is not supported in 1.0. Quintry is licensed under the
Apache License 2.0 (see LICENSE).
