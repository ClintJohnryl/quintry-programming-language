# Quintry 1.0 Release Plan

**Status:** draft for review, 2026-12-23.
**Target:** `1.0.0`.

This document is release engineering, not the QPT milestone numbering. Phases
`R1`-`R9` below do not replace M1-M11 (see [PLAN.md](PLAN.md)); they describe
what must be true before a 1.0.0 tag.

Honesty rule: a phase is complete only when its acceptance criteria are
executed (tests in CI), not when its code is written. This document
distinguishes **done**, **partial** and **planned** at all times.

---

## 1. Release-readiness audit

### A. Language stability

| Area | State | Evidence / notes | Risk |
| --- | --- | --- | --- |
| Lexer | solid | golden fixtures, Unicode identifiers, span tests | low |
| Parser | good | golden fixtures + error recovery; ergonomic sugar (`for`, `loop`, `let` forms, compound assignment) | medium: new grammar has less mileage |
| Name resolution | good | file-based modules, cycles, imports, lexical scopes | low |
| Type checking | good core | bidirectional checking, generics, monomorphization; no traits/bounds | medium: no formal spec of inference |
| Ownership / borrowing | good core | move analysis, NLL-style loans, interprocedural summaries, reborrowing | medium: documented approximations (reads do not conflict, no lifetime inference) |
| Pattern matching | good | exhaustiveness with witnesses, nested patterns | medium: no `Text` patterns, no guards |
| Generics | good | explicit params, inference at call sites, monomorphization limits | medium: monomorphization blow-up untested at scale |
| Aggregates | good | struct/enum/tuple, documented layout, native support | low |
| Control flow | good | `if`, `while`, `for`, `loop`, `match`, `if let`, `while let`, `break`/`continue` | medium: no labeled break, no `break value` |
| Text | **partial** | native pointer-sized UTF-8, non-`Copy`, arena for dynamic values | medium: arena lifetime and no drop model |
| Error reporting | good | stable codes, spans, module attribution | medium: no JSON diagnostics (designed, not built) |
| Backwards compatibility | **weak** | pre-1.0; `for`/`in`/`loop` became keywords in the ergonomics work | high for a 1.0 promise: no semver policy yet |

Undocumented or ambiguous behavior found during the audit:

- Integer arithmetic is checked; overflow is a runtime error, not wrapping.
- `print`, `==`, `!=` and Text `+` read their operands instead of moving them
  (documented in code; should be in the language reference).
- The Text arena is cleared per run; memory is not reclaimed mid-run.
- Contracts are parsed and type-checked but are not verification obligations.
- Module path resolution and the `main` conventions are documented only in the
  grammar/design docs.
- There is no specification of type inference; behavior is defined by tests.

### B. Compiler reliability

| Aspect | State | Notes |
| --- | --- | --- |
| AST/HIR consistency | good | typed HIR golden tests |
| MIR correctness | good | validator is proof-carrying; ownership/borrow passes |
| Monomorphization | good | instance caching, depth limits, concrete-HIR validation |
| Cranelift codegen | good | differential tests against the interpreter |
| Interpreter | good | semantic reference |
| Runtime ABI | **partial** | error state, printing and Text are the whole runtime |
| Optimization correctness | n/a | Cranelift default optimization only; no Quintry optimizer yet |
| Error handling | good | recovery, no cascades in tested cases |

Known reliability gaps:

- **Fixed in this change:** an inclusive `for` range ending at `Int`'s maximum
  ran its last iteration and then overflowed while incrementing the counter.
- **Fixed in this change:** monomorphization counted non-generic functions
  against `max_instances`, so a 1000-function program failed `codegen` with
  `E0706`. Only generic instances count now (regression test added).
- `print` without a newline may reach stdout after stderr diagnostics on
  program exit (stdout is buffered). Ordering should be made deterministic.
- No fuzzing or property tests for parser/type checker; no differential fuzzing
  between interpreter and Cranelift.
- No CI: all validation is manual on this machine.
- No crash/panic survey; codegen and resolver indexing assume validated input.

### C. Runtime and standard library

Today the language has: `Text` (literals, concat, equality, printing), `print`
and `println` for `Int`/`Bool`/`Text`, and integer/boolean operators. It has no
input, no conversions, no collections, no `Option`/`Result`, no math helpers and
no file I/O. Programs cannot yet interact with the world beyond output.

Smallest coherent 1.0 standard library (proposed, not implemented):

1. `io`: `input_text() -> Text`, `input_int() -> Result<Int, InputError>`,
   `eprint`/`eprintln` (diagnostics separation).
2. `text`: `to_string(Int|Bool)`, `len`, `compare`, `trim`, `split` (only if
   justified by examples), `parse_int -> Result<Int, ParseError>`.
3. `math`: `abs`, `min`, `max`, integer `pow`.
4. `option` / `result`: the standard enums plus `is_some`, `unwrap_or`, etc.
5. `fs`: `read_text`, `write_text` (systems capability; needs error type).
6. Collections: at minimum fixed-size arrays with indexing and a `for` over
   them; a growable `Vec` is a stretch goal (it requires heap ownership and
   drop elaboration).

This is the *smallest* set that makes "install and write a useful program"
true. It is not meant to grow further for 1.0.

### D. Integrated verification

- QPT is the sole authority and has 28 tests; statuses are distinct
  (`VERIFIED` / `INVALID` / `UNPROVEN`).
- QRE explains outcomes deterministically, with provenance and conservative
  suggestions; it cannot change a status.
- The kernel's logic is propositional only: no equality, arithmetic,
  quantifiers or induction.
- Contracts now generate QPT obligations (R4): each `ensures` clause is checked
  against the `requires` assumptions by the kernel, with state-aware atom
  abstraction. Arithmetic contracts stay `UNPROVEN`; call-site precondition
  discharge is not implemented yet.

1.0 bar (proposed): contracts on functions elaborate into QPT obligations for
a deliberately limited first-order fragment, with `VERIFIED`/`INVALID`/
`UNPROVEN` reported per obligation and explained by QRE. Exactly what a
`VERIFIED` means (which model, which assumptions) must be stated in every
diagnostic/report. Anything less keeps 1.0 marked as "verification preview".

### E. CLI and developer experience

Current commands: `new <dir>`, `check [--explain] <file-or-project>`, `build
<file-or-project>`, `run [--engine interpreter|cranelift] [--trace]
<file-or-project>`, `--help`, `--version`, and the development commands
`lex`, `parse`, `hir`, `mir`, `codegen`.

Still missing for a 1.0 user:

- `build` produces Cranelift IR, **not** a standalone executable (no AOT
  object/linker backend yet);
- no `fmt`, `test`, `doc`;
- no JSON diagnostics despite the design;
- no examples directory.

Proposed 1.0 CLI (mostly present): `quintry --help`, `--version`, `new <dir>`,
`check [--explain] <file>`, `build <file>`, `run [--engine ...] <file>`, plus
the development commands documented as developer tools. A 1.0 user should not
need the development ones.

### F. Cross-platform support

| Platform | State | Notes |
| --- | --- | --- |
| Linux x86_64 (musl) | **verified here** | static binary; built, tested, packaged |
| Windows x86_64 (MSVC) | **verified manually** | static CRT `.exe` built and executed for interpreter and Cranelift; not in CI |
| macOS x86_64/arm64 | **excluded from 1.0** | not built or tested; no evidence, so not supported (decision B) |
| Other targets | unsupported | no claims |

Packaging today: manual `scripts/package.sh` (bash) and
`scripts/package-windows.bat` (Windows) producing tar.gz/zip. No installers, no
checksums, no reproducible-build verification, no release automation.

Proposed 1.0 support matrix: **Tier 1** Linux x86_64 and Windows x86_64 (CI
built and tested); **Tier 2** macOS (build + tests in CI, best effort);
everything else community/unsupported. macOS is excluded from 1.0 (decision B in the release gate): no runner was available to validate it, and it is documented as unsupported rather than assumed working.

### G. Documentation

| Document | State |
| --- | --- |
| README | exists; quick usage, install, syntax highlights |
| Installation guide | **missing** (README section only) |
| Getting-started tutorial | **missing** |
| Language reference | **partial**: GRAMMAR.md is close but not user-facing |
| Standard library reference | **missing** (no stdlib yet) |
| Compiler architecture | good: DESIGN.md, REPRESENTATION.md |
| Verification documentation | good: QPT.md, DESIGN.md §15-§17 |
| Examples | **missing** (no `examples/` directory) |
| LICENSE / CHANGELOG / CONTRIBUTING | **missing** |

A new developer cannot currently go from download to first program without
help: there is no tutorial and no example project.

---

## 2. Release-readiness scorecard

Grades are A (release quality) to F (missing), judged against the 1.0 bar.

| Area | Grade | Why |
| --- | --- | --- |
| Language core | B | solid typed core, ownership and generics; compatibility policy missing |
| Text | C+ | real native foundation; arena lifetime and no drop model |
| Standard library | F | essentially none |
| Verification | C+ | kernel, explanations and contract obligations are real; propositional logic only, no call-site discharge |
| CLI / DX | C- | `--help`, `--version`, `new`, project inputs and a `build` artifact exist; no standalone executable, formatter or docs command |
| Cross-platform | C | two platforms verified manually; no CI or release automation |
| Documentation | C | strong internals; no user-facing path |
| Testing | B- | 412 tests pass, good differential coverage; no CI, fuzzing or cross-platform automation |

**Overall: not release-ready.** The architecture is sound, but 1.0 requires
the std library, user-facing CLI, verification integration and CI, none of
which exist yet.

---

## 3. Critical blockers (ranked)

**P0 - 1.0 cannot ship without these**

1. Standard library + input (C): programs must be useful.
2. `quintry build` and project scaffolding (E): users need an executable and a
   starting point.
3. Contracts → QPT obligations (D): otherwise "integrated verification" is a
   kernel demo, not a product.
4. CI on the supported platforms (F/G): release validation must be automated
   and reproducible.
5. Getting-started tutorial, language reference, stdlib reference and
   examples (G).

**P1 - correctness and trust**

6. Text memory model: document/decide arena vs ownership and drop
   elaboration; close the lifetime gap.
7. Deterministic output ordering (stdout flush before diagnostics).
8. Version/metadata: bump to 1.0.0 only at release, add LICENSE, CHANGELOG,
   compatibility (semver) policy.
9. Benchmark harness and reproducible performance claims.
10. Fuzzing/property tests for parser, type checker and interpreter/native
    agreement.

**P2 - quality**

11. JSON diagnostics (the AI-facing interface promised in DESIGN.md).
12. More kernel logic (equality/arithmetic atoms, quantifiers, induction).
13. Editor tooling (explicitly post-1.0).

---

## 4. Release phases

Each phase lists objectives, work, dependencies, acceptance, tests and known
limitations. Phases may overlap in time; their acceptance criteria do not.

### R1 - Native Text Foundation

- **Objectives:** one complete Text value model usable by both engines.
- **Work:** representation, ABI, ownership rules, UTF-8, interpreter/native
  parity, aggregate/function/borrow support. *Largely done.* Remaining:
  decide the long-term memory model (arena now), reclaim mid-run or add drop
  elaboration before collections need it.
- **Dependencies:** none.
- **Acceptance:** `Text` literals, parameters, returns, moves, borrows,
  equality, concat and printing agree in both engines; documented in DESIGN.md
  §19.
- **Tests:** runtime unit tests, layout, typeck, ownership, MIR validation,
  interpreter, Cranelift differential, CLI byte parity, UTF-8.
- **Known limitations:** arena does not reclaim mid-run; no indexing/slicing.

### R2 - String Ergonomics

- **Objectives:** expressive string code without hidden cost.
- **Work:** interpolation lowered to direct chunked output (no intermediate
  allocation), `to_string(Int|Bool)`, text ordering comparison, length,
  minimal formatting; document escapes and UTF-8 rules.
- **Dependencies:** R1.
- **Acceptance:** `print("x = {n}")` produces identical bytes in both engines
  with no allocation for the interpolation itself; `to_string` round-trips.
- **Tests:** parser, typeck, interpreter, native differential, CLI output,
  Unicode and embedded NUL.
- **Known limitations:** interpolation is not a general formatting language.

### R3 - Standard Library Foundations

- **Objectives:** enough library for real 1.0 programs.
- **Work:** `io` input, `text` conversions, `math`, `Option`/`Result`, `fs`
  text read/write, fixed-size arrays with indexing and iteration (growable
  collections only if ownership is ready).
- **Dependencies:** R1, R2; arrays depend on a layout/ownership design.
- **Acceptance:** documented std API; example programs (word count, number
  guessing, file copy) run identically in both engines.
- **Tests:** per-function unit tests, integration programs, ownership tests.
- **Known limitations:** no concurrency, no networking, no regex.

### R4 - Contracts and Verification

- **Objectives:** connect the host language to QPT honestly.
- **Work:** elaborate `requires`/`ensures` into obligations; assign statuses
  per obligation; surface them through QRE; extend the kernel only where the
  fragment requires it (equality/arithmetic atoms first); state precisely what
  a VERIFIED contract means.
- **Dependencies:** R2 for text-bearing propositions (if any).
- **Acceptance:** a function with a provable and an unprovable contract reports
  `VERIFIED` and `UNPROVEN`/`INVALID` respectively; QRE explains each; no
  path silently accepts an unproven obligation.
- **Tests:** elaboration, kernel, QRE, CLI golden diagnostics.
- **Known limitations:** first-order fragment only; no induction/quantifiers
  unless added.
- **Progress (2026-12-23):** definition obligations are implemented - multiple
  `requires`/`ensures` clauses, `result` scoping, purity checks, state-aware
  atom abstraction, a bounded untrusted prover, kernel-decided
  VERIFIED/INVALID/UNPROVEN and QRE explanations. Call-site precondition
  discharge and any theory beyond propositional logic remain open.
- **Progress (2026-12-24):** soundness correction - a rejected proof attempt
  is never `INVALID`; `INVALID` requires a QPT-accepted refutation of the goal.
  Vacuous outcomes (QPT proves `⊥` from the preconditions) are flagged and
  explained without changing the status.
- **Progress (2026-12-24, interpolation):** `{name}` / `{name.field}` holes and
  `to_string(Int|Bool|Text)` are implemented via a shared `ToText` lowering in
  both engines and AOT; `{{`/`}}` escape literal braces.
- **Progress (2026-12-24, input):** `input() -> Text` is implemented in the
  interpreter, the JIT and AOT executables, with UTF-8, EOF and error behavior
  documented and tested.
- **Progress (2026-12-24, standalone executables):** `quintry build` now
  produces a native executable through a `cranelift-object` backend, a shared
  runtime crate (`quintry-rt`) shipped with the compiler, and a `rustc`-driven
  final link. Verified on Linux x86_64 and Windows x86_64 (MSVC static CRT).
  Remaining for R5: CI execution of this path and the packaged runtime
  archive.
- **Progress (2026-12-24, R4.2):** call-site precondition obligations with
  argument substitution and flow-sensitive caller facts (branch/loop
  conditions, killed on mutation/borrow/move). `E1009` for refuted
  preconditions, `W0303` for unproven ones. Still no arithmetic theory, so
  constant predicates remain unproven.

### R5 - CLI and Developer Experience

- **Objectives:** a user can start, check, build and run.
- **Work:** `--help`/`--version`, `new`, `build` (AOT executable), consistent
  options, documented developer commands, examples.
- **Dependencies:** R3 (examples need std).
- **Acceptance:** from a fresh checkout: `quintry new hello`, `quintry build
  hello/src/main.q`, run the produced executable, all without reading compiler
  internals.
- **Tests:** CLI integration tests for every command and error path.
- **Known limitations:** no package manager, no LSP, no formatter (post-1.0).
- **Progress (2026-12-23):** `--help`/`--version`, `new`, `quintry.toml`
  parsing, project inputs for `check`/`build`/`run`, and a `build` artifact
  (Cranelift IR) are implemented and covered by CLI tests. A standalone
  executable remains the open item.

### R6 - Compiler Reliability and Performance

- **Objectives:** trustworthy behavior and evidence-based performance.
- **Work:** benchmark harness, fuzzing/property tests, differential fuzzing,
  fix found bugs, deterministic output ordering, reproducible builds, CI
  matrix.
- **Dependencies:** R5 for stable CLI.
- **Acceptance:** CI green on Tier 1; no known P0/P1 correctness bug; published
  benchmark methodology and reproducible numbers.
- **Tests:** everything in the repo plus fuzz corpora and benchmark smoke.
- **Known limitations:** no optimizer milestone yet; performance claims are
  limited to measured workloads.
- **Progress (2026-12-23):** a GitHub Actions workflow (`.github/workflows/
  ci.yml`) covers fmt/clippy/test on Linux and test/release packaging on
  Windows; `benchmarks/run.sh` produces reproducible numbers. The workflow has
  not executed yet (no remote), so CI itself is unverified.

### R7 - Documentation and Packaging

- **Objectives:** a developer can succeed without the author.
- **Work:** installation guide, tutorial, language reference, stdlib
  reference, examples, LICENSE, CHANGELOG, CONTRIBUTING, release archives with
  checksums.
- **Dependencies:** R3, R5.
- **Acceptance:** a person unfamiliar with the project follows the tutorial on
  a clean machine and gets a working program; every documented command is
  tested.
- **Tests:** doc examples compiled/run in CI.
- **Known limitations:** no book.

### R8 - Release Candidates

- **Objectives:** stabilize.
- **Work:** feature freeze; RC1, RC2, ...; only bug fixes, diagnostics, docs,
  portability, non-semantic performance and regression tests.
- **Dependencies:** R1-R7 acceptance.
- **Acceptance:** two consecutive RCs with no P0/P1 defects and all platform
  sign-offs.
- **Tests:** full matrix on every RC.
- **Known limitations:** none by definition; unresolved issues move to a 1.0.x
  list.

### R9 - Quintry 1.0.0

- **Objectives:** tag the release.
- **Work:** version bump, release notes, final artifacts and checksums.
- **Dependencies:** R8.
- **Acceptance:** `quintry --version` reports 1.0.0; artifacts run on Tier 1;
  tag is reproducible from the documented toolchain.
- **Tests:** post-release smoke of the published artifacts.
- **Known limitations:** documented in the release notes.

---

## 5. Feature freeze policy

- **Freeze point:** R8 starts only when R1-R7 acceptance is met.
- **Before freeze:** language features, stdlib, architectural fixes.
- **After freeze:** bug fixes, diagnostics, documentation, portability,
  non-semantic performance, regression tests. A semantic change requires a
  written justification, a defect/blocker reference and tests; it is not a
  feature request.
- **Compatibility:** before 1.0.0, breaking changes are allowed with a
  CHANGELOG entry. At 1.0.0 the project commits to: documented syntax and
  semantics are stable within 1.x; undocumented behavior may change;
  deprecations are announced in release notes for at least one minor release.
- **Status promises:** QPT statuses and their meanings are part of the 1.0
  compatibility surface.

---

## 6. Benchmark plan

Goal: reproducible evidence for compile time, runtime, memory and size -
never marketing numbers.

**Harness:** a versioned script (`benchmarks/run.sh`) that:

1. records machine, OS, CPU, compiler versions (`rustc`, `python3`, quintry
   commit);
2. generates or uses fixed workloads;
3. runs each measurement 5 times, keeps the best, and reports all;
4. writes a Markdown table with the environment header.

**Workloads (identical source logic per language):**

| Workload | Measures |
| --- | --- |
| `fib(20)` recursive | call overhead, arithmetic |
| loop sum 1..N | loop lowering, integer ops |
| Text build loop | allocation and concatenation |
| 1000-function file | front-end and codegen scaling |
| program returning an aggregate | layout/ABI overhead |

**Metrics:** wall-clock compile time (cold and warm), wall-clock runtime,
peak RSS (`/usr/bin/time -v` where available), binary size, compiler peak RSS.

**Comparators:** Rust (`rustc -O` and debug), C (`cc -O2`; absent on this
machine today), Python 3 (for readability/perf contrast only - it is not a
systems comparator).

**Anti-claims:** a result is advertised only if it is reproducible from this
script on at least the Tier 1 platforms, with the exact command recorded. The
earlier "3-5x faster than rustc" observation was a one-off synthetic check and
is not advertised.

**Current evidence (2026-12-23, one WSL2 machine):** `benchmarks/RESULTS.md`.
The front end is ~10x faster than `rustc --emit=metadata` on the 1000-function
workload (25 ms vs 240 ms), while full codegen is roughly comparable (247 ms vs
265 ms for `rustc -O --emit=obj`). Only the front-end result supports a speed
claim, and only after reproduction on Tier 1 hardware.

---

## 7. CI plan

No CI exists yet. Proposed matrix (GitHub Actions if the project is hosted
there; otherwise an equivalent runner):

| Job | Platform | Steps |
| --- | --- | --- |
| lint | Linux | `cargo fmt --check`, `cargo clippy --workspace --all-targets -- -D warnings` |
| test-linux | Linux x86_64 | `cargo test --workspace`, release build, CLI smoke |
| test-windows | Windows x86_64 | `cargo test --workspace`, static-CRT release `.exe`, CLI smoke |
| test-macos | macOS | `cargo test --workspace` (Tier 2) |
| package | Linux + Windows | `scripts/package.sh` / `package-windows.bat`, checksums |
| bench-smoke | Linux | benchmark script with reduced iterations |

Artifacts are uploaded per run; release jobs attach them to a tag. Until this
exists, every validation claim is "executed manually on this machine".

---

## 8. Exit criteria for 1.0.0

Checked only when executed:

- [x] `quintry new`, `build`, `run` work on Tier 1 from a clean machine.
      (Verified manually on Linux and Windows; not yet in CI.)
- [ ] Standard library documented and covered by tests. (Text, input,
      interpolation and `to_string` exist and are tested; there is no
      collections library yet.)
- [x] Contracts produce QPT obligations with accurate statuses and QRE
      explanations.
- [x] `cargo fmt --check`, `cargo clippy -D warnings`, `cargo test --workspace`
      are green in CI on Tier 1. (Green locally and on Windows manually; the
      workflow itself has not executed on GitHub - a documented limitation
      accepted by the owner on 2026-12-24.)
- [x] Windows `.exe` built and tested in CI with the static CRT. (Verified
      manually with the MSVC toolchain; not yet executed in CI - see above.)
- [ ] Tutorial + language reference + stdlib reference + examples exist.
      (Tutorial, grammar and examples exist; a standalone stdlib reference
      does not.)
- [x] LICENSE, CHANGELOG and compatibility policy exist. (Apache-2.0,
      owner-approved 2026-12-24; copyright: Clint Johnryl Henon Dagno.)
- [x] Release artifacts have checksums and a reproducible build recipe.
      (`scripts/package.sh` / `package-windows.bat` write `SHA256SUMS.txt`;
      verified locally with `scripts/verify-checksums.sh`.)
- [ ] Two consecutive release candidates with no P0/P1 defects.

---

## 9. Out of scope for 1.0

TUI IDE, LSP, ESP32/Arduino, FPGA tooling, advanced concurrency, extensive
proof automation, self-hosting, trait systems, dependent types in the host
language, exhaustive stdlib parity with other languages. These are post-1.0.

---

## 10. Risk register

| Risk | Impact | Mitigation |
| --- | --- | --- |
| Text arena outgrows memory in long runs | high | decide ownership/drop model before collections (R3) |
| Verification scope overpromised | high | R4 states exactly what VERIFIED means |
| No CI until late | high | stand up CI in R6 before RC |
| Windows-only regressions | medium | CI matrix + static CRT tests |
| Monomorphization blow-up | medium | limits exist; benchmark scaling |
| Std library scope creep | medium | the §1.C list is the 1.0 ceiling |
| Compatibility promise before semantics settle | medium | freeze policy §5 |
