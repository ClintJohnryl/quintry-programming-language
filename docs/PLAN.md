# Quintry Implementation Plan

**Status:** Proposal v0.1, awaiting architectural approval.
**Date:** 2026-12-23.

This document covers steps 1-9 of the specification's immediate assignment: environment audit, project structure, backend research, dependencies, milestones, risks, and the open decisions that need approval. Grammar, type system, and IR proposals live in [DESIGN.md](DESIGN.md).

## 1. Environment audit

| Item | Finding |
| --- | --- |
| OS | WSL2, Linux 6.6, x86_64 |
| CPUs | 8 |
| Disk | ~954 GB free on `/` |
| git | 2.53.0 |
| Rust | 1.100.1 (stable, installed via rustup during this session) |
| C toolchain | **missing** (no `cc`, `gcc`, `clang`, `ld`) |
| LLVM | missing |
| wasmtime | missing |
| sudo | available but requires a password |

Consequences:

- `cargo check` works today; `cargo build`/`cargo test` of anything that links a binary needs a linker.
- Native linking needs `build-essential` (or `gcc` + `binutils`) installed with sudo by the user.
- An LLVM backend would additionally need LLVM development packages; a Cranelift backend does not.
- Until a linker is available, we can still design, write code, and type-check it, but we cannot honestly claim anything "works" (spec principle 10).

## 2. Project structure

Current state:

```text
quintry/
├── Cargo.toml              # workspace
├── .cargo/config.toml       # musl + rust-lld workaround (no system cc/ld yet)
├── rust-toolchain.toml
├── README.md
├── docs/
│   ├── SPEC.md
│   ├── PLAN.md
│   ├── DESIGN.md
│   └── GRAMMAR.md          # finalized initial grammar
└── crates/
    └── qsc/
        ├── src/
        │   ├── main.rs     # `quintry` CLI
        │   ├── lib.rs
        │   ├── diag.rs     # spans, diagnostics, line/column index
        │   └── lexer.rs    # lexer + unit tests
        └── tests/
            ├── lexer_golden.rs
            └── golden/lexer/   # .q fixtures + blessed .golden output
```

Proposed after approval:

```text
quintry/
├── Cargo.toml              # workspace
├── crates/
│   ├── qsc/                # compiler: lexer → parser → HIR → MIR → typeck/borrowck → codegen
│   │   └── src/
│   │       ├── main.rs     # `q` CLI
│   │       ├── lib.rs
│   │       ├── diag.rs     # structured diagnostics (human + JSON renderers)
│   │       ├── lexer/
│   │       ├── parser/
│   │       ├── ast/
│   │       ├── hir/
│   │       ├── mir/
│   │       ├── typeck/
│   │       ├── borrowck/
│   │       └── codegen/
│   └── qpt/                # trusted proof kernel: zero dependencies, no unsafe
├── examples/               # .q programs used by end-to-end tests
├── tests/                  # integration tests
└── docs/
```

Rationale:

- **One compiler crate first.** Module boundaries are cheap to move later; premature crate splits slow builds and force API decisions too early. The spec explicitly warns against empty abstractions.
- **`qpt` is split out from day one of its existence** because the trusted kernel must be dependency-free and independently auditable. It is not created until phase 4 (no empty crate).
- `qre` starts as a module of `qsc` (it consumes compiler diagnostics); split it out only if it grows an independent API.
- Backend implementations live behind a small trait so Cranelift and LLVM can coexist later.

## 3. Compiler backend research

| Option | Pros | Cons |
| --- | --- | --- |
| **Cranelift** (`cranelift-codegen`, pure Rust) | fast compilation, easy to embed, JIT for tests, no system deps, used by Wasmtime | weaker optimization than LLVM, API churn |
| **LLVM** (`inkwell`/`llvm-sys`) | best optimization, mature | huge build dependency, needs LLVM dev packages, unsafe FFI, slow builds |
| **Emit C** | simple, portable | imprecise codegen, needs a C compiler anyway, bad debugging story |
| **Wasm** (`wasm-encoder`) | hermetic, easy to test in sandbox | not native performance, extra runtime dependency |

**Recommendation:** build a MIR interpreter first (semantics oracle, no backend needed), then add **Cranelift** as the first native backend, and keep **LLVM** behind a feature flag for later optimization work. The backend interface stays tiny: `fn compile(module: &MirModule) -> ObjectFile`.

## 4. Foundational dependencies

Runtime dependencies of the compiler (initial):

- `cranelift-codegen`, `cranelift-frontend`, `cranelift-module`, `cranelift-object` - native backend.
- `serde`, `serde_json` - machine-readable diagnostics (AI interface).
- `unicode-ident` - correct Unicode identifiers.

Deliberately avoided initially:

- parser generators (`lalrpop`, `pest`, ...) - a hand-written recursive-descent parser gives better errors and error recovery;
- `logos` - a hand-written lexer is small, and precise spans/errors matter here;
- `clap` - a compiler CLI is small; add it only if the flag surface grows;
- `salsa` - incremental compilation is a later phase; introducing it early shapes everything around it.

Dev dependencies: `insta` (snapshot tests), `pretty_assertions`, `proptest` (later).

The `qpt` kernel has **zero** dependencies (only `core`/`std` as needed) and forbids `unsafe`.

## 5. Milestones

Each milestone ends with tests that actually run (once a linker is available) and a short design note.

| # | Milestone | Deliverable / acceptance |
| --- | --- | --- |
| M0 | Environment + plan | this document, repo skeleton, toolchain installed |
| M1 | Scaffold + diagnostics + lexer | **done:** `quintry lex file.q` dumps tokens; 16 unit tests + 10 golden fixtures; human diagnostic rendering (JSON rendering moves to M10) |
| M2 | Parser + AST | `quintry parse file.q` dumps AST; snapshot tests; basic error recovery |
| M3 | Name resolution + type checking | `quintry check file.q`; monomorphic core; bidirectional checking |
| M4 | HIR + MIR + interpreter | `quintry run file.q` executes a subset; interpreter is the semantics oracle |
| M5 | Cranelift backend + CLI | `quintry build examples/fib.q` produces a native executable with the same output as the interpreter |
| M6 | ADTs, pattern matching, generics | matching exhaustiveness; monomorphization |
| M7 | Ownership + borrow checking | moves, borrows, no use-after-move; NLL-style liveness |
| M8 | QPT kernel | independent crate; dependent type theory core; NbE checker; property tests |
| M9 | Contracts + verification | elaboration of `requires`/`ensures` into QPT; proof obligations; simple proofs checked |
| M10 | QRE | structured failure explanations: VERIFIED / INVALID / UNPROVEN with counterexamples where available |
| M11 | Incremental + optimization | dependency-aware caching, proof cache invalidation, LLVM backend, benchmarks |

The specification's first milestone (parse, type-check, compile a small program) is M5.

## 6. Architectural risks

1. **Semantics gap (highest risk).** Source-level proofs do not automatically say anything about generated machine code. A "VERIFIED" status must state exactly what was verified and under which model. Mitigation: verify at HIR level first, keep the translation assumptions explicit in diagnostics, and never label a property verified beyond what the checked proof says.
2. **Scope.** Quintry is three products at once: systems language, proof assistant, AI feedback loop. Mitigation: strict layering, the milestone order above, and refusing to start a phase before the previous one is tested.
3. **Kernel soundness.** A bug in QPT makes everything it "verifies" worthless. Mitigation: tiny trusted core, no `unsafe`, no dependencies, extensive tests including known paradoxes that must be rejected.
4. **Two logics.** The host language type system is not dependent; QPT is. Bridging them (contract elaboration) is research-flavored. Mitigation: keep QPT standalone and usable first; bridge with a deliberately limited, first-order logic over program expressions.
5. **Borrow checking complexity.** Mitigation: start with simple affine ownership, add NLL-style liveness, avoid full Rust parity.
6. **Incremental correctness.** Caching a proof result under wrong assumptions is worse than a slow build. Mitigation: hash every assumption into the cache key; invalidate conservatively.
7. **Backend churn.** Cranelift's API changes. Mitigation: pin versions, isolate behind one module.
8. **Diagnostic schema churn.** AI-readable output is an interface. Mitigation: version the JSON schema (`quintry.diag.v1`) and snapshot-test it.
9. **Performance claims.** No benchmarks until M5, and never at the cost of correctness.

## 7. Approved decisions (2026-12-23)

All open questions were resolved by the project owner:

1. **Syntax:** Rust-like braces - finalized in [GRAMMAR.md](GRAMMAR.md).
2. **Backend:** Cranelift first; LLVM as a future optional backend.
3. **Verification:** contracts elaborated into QPT proof obligations; the host language stays practical and ownership-based, not dependently typed.
4. **Generics:** explicit, without trait/constraint bounds initially.
5. **Crates:** one compiler crate (`qsc`); QPT becomes its own crate when implemented.
6. **CLI:** `quintry`.
7. **Environment:** `build-essential` is not installed yet; the musl + `rust-lld` workaround is used meanwhile.

Additional approved decisions:

- entry point `fn main()`;
- a simple file-based module system;
- basic console I/O and file operations;
- the MIR interpreter is the semantic reference before any backend work;
- keep compiler, trusted verifier, and QRE separated;
- no `unsafe` Rust in the initial implementation;
- no unnecessary dependencies or speculative abstractions.

## 8. Progress log

- **2026-12-23 - M0:** environment audited; Rust 1.100.1 installed; no system C toolchain, so builds use the self-contained musl target with `rust-lld` (see `.cargo/config.toml`).
- **2026-12-23 - M1:** workspace and `qsc` crate scaffolded; grammar finalized in `GRAMMAR.md`; lexer implemented with golden tests covering valid and invalid tokens, comments, strings, numbers, and source locations. 16 unit tests and 10 golden fixtures pass; `clippy -D warnings` is clean. JSON diagnostic rendering deferred to M10.
- **2026-12-23 - M2:** AST (`ast.rs`, with a stable S-expression serializer) and recursive-descent/Pratt parser (`parser.rs`) implemented, including error recovery; `quintry parse <file>` added; 11 parser golden fixtures and 30 parser unit tests. `cargo fmt --check`, `clippy --workspace --all-targets -- -D warnings`, and `cargo test --workspace` pass.
- **2026-12-23 - M3:** name resolution with a file-based module system, typed HIR (`hir.rs`), and a monomorphic type checker (`sema/`) implemented; `quintry check` and `quintry hir` added; 35 semantic unit tests and 8 HIR golden fixtures. Generics and `match` are explicitly unsupported (E0310) until M6; theorem checking is deferred with a warning (W0301).
- **2026-12-23 - M4:** MIR (`mir/mod.rs`), HIR→MIR lowering (`mir/lower.rs`), a proof-carrying validator (`mir/validate.rs`), and a deterministic interpreter (`mir/interp.rs`) implemented; `quintry mir` and `quintry run [--trace]` added; 6 MIR golden fixtures and interpreter/validator unit tests. Arithmetic traps on overflow and division by zero; runtime errors carry source locations; step and call-depth limits are enforced. References and `match` are rejected explicitly (E0410/E0310).
- **2026-12-23 - M5:** Cranelift 0.139.1 JIT backend (`codegen/`) with a documented internal ABI, checked i64 arithmetic via overflow instructions, division guards, and error propagation through a small runtime ABI (`codegen/runtime.rs`); `quintry codegen` and `quintry run --engine interpreter|cranelift` added; 18 backend tests including differential interpreter/native execution. Deviation documented: invoking JIT code has no safe Rust API, so one audited `unsafe` trampoline is the only unsafe code (crate is `deny`, not `forbid`). Text and aggregate values are rejected (E0501), not miscompiled. Builds stay on the musl + `rust-lld` configuration.
- **2026-12-23 - M6.1/M6.2 (partial M6):** structs/enums verified end-to-end (construction, field access, variants, payload validation). Pattern matching implemented: typed HIR patterns, arm-scoped bindings, exhaustiveness/usefulness analysis with witness patterns (`sema/exhaustiveness.rs`), MIR `Downcast` projections, `Discriminant` reads and a defensive `Trap` terminator; `match` lowers to explicit control flow. New codes: E0601 non-exhaustive match, W0601 unreachable pattern. Differential tests cover scalar matches (enum matches remain interpreter-only until M6.5). Generics (M6.3), monomorphization (M6.4) and native aggregates (M6.5) remain.
- **2026-12-23 - M6.3/M6.4:** generics and monomorphization implemented: `Type::Param`/`Type::Adt { def, args }`, declaration-owned `ParamId`s, substitution and unification (`sema/infer.rs`), generic function/struct/enum/alias checking, call-site inference plus turbofish `f::<Int>(...)`, and a deterministic monomorphization phase (`sema/mono.rs`) with instance caching, recursion/depth limits and concrete-HIR validation. MIR lowering, validation, interpreter and Cranelift consume concrete instances; scalar generic functions run natively and agree with the interpreter. Generic ADTs execute in the interpreter; native aggregate representation remains M6.5.
- **2026-12-23 - M6.5:** native aggregate representation implemented: `docs/REPRESENTATION.md` (deterministic struct/enum layout, pointer-passing ABI, sret returns), a Cranelift-independent layout component (`mir/layout.rs`), and Cranelift support for structs, enums, nested and generic aggregates, aggregate arguments/returns, defensive downcast checks and pattern-generated branches. `Text` and aggregate-returning `main` remain unsupported natively (E0501). 26 backend tests including differential interpreter/JIT agreement for aggregates.
- **2026-12-23 - M7:** mutable bindings and assignment implemented across the pipeline: grammar/parser (`place = expr;`), HIR assignment with resolved places and root-mutability enforcement (`E0801`, `E0802`), MIR writes reusing `Place`/`Assign`, interpreter writes through projections, and Cranelift stores at layout-computed offsets. Mutation in loops, branches, nested and generic struct fields, plus runtime-error agreement, are differentially tested. No borrow checker yet.
- **2026-12-23 - M8.1:** ownership foundations implemented: documented move/`Copy` semantics, structural `Copy` classification shared with MIR lowering, and a CFG-aware fixed-point may-analysis over move paths with partial-move tracking (`mir/ownership/`). Diagnostics E0901-E0905 carry related move spans. All existing programs remain ownership-clean; 22 ownership tests added. Borrow checking (M8.2) is not implemented yet.
- **2026-12-23 - M8.2:** borrow checking implemented: MIR `Rvalue::Ref`, loan discovery with stable ids, reference-flow may-analysis, liveness-based loan expiry, projection-aware place overlap, and conflict detection for borrow creation, moves and writes. `&mut` requires a mutable place (E0910). New codes E0910-E0914 with loan-origin notes. Not full borrow checking: no reborrowing or lifetime inference, and references stay opaque at runtime until M8.4. 24 borrow tests; full suite passes.
- **2026-12-23 - M8.3:** loan regions refined with symbolic parameter loan sources and interprocedural function summaries (monotone fixed point over the call graph), precise returned-reference provenance, dangling-return detection (E0915), and direct-callee operands in MIR. Reborrowing is documented as unobservable until dereference exists. 16 new NLL/interprocedural tests (273 total); full suite, fmt and clippy pass.
- **2026-12-23 - M8.4:** references given a runtime representation: the interpreter uses safe storage locators (frame id + local + projection, checked resolution, controlled errors) and Cranelift lowers `Rvalue::Ref` to real addresses by spilling borrowed scalars to stack slots. Reference programs (aggregate fields, nested projections, references inside structs, generic and recursive functions) now execute natively and agree with the interpreter. No dereference syntax or drop glue exists yet; documented in REPRESENTATION.md.
- **2026-12-23 - M8.5:** dereferencing and reborrowing implemented: `*place` (chained) in the grammar, HIR places with mutable derefs, MIR `Projection::Deref` (validator/layout/lowering), interpreter cross-frame place resolution, Cranelift pointer loads/stores, and a parent/child loan model with resolved target sets and ancestor suspension. Mutability rules E0910/E0917. 17 new tests (295 total); interpreter and native backend agree.
- **2026-12-23 - M9:** QPT trusted kernel implemented as a zero-dependency `qpt` crate: propositions (⊤ ⊥ ∧ ∨ →), explicit proof terms, de Bruijn contexts, a bidirectional checker with recursion limits, and the VERIFIED/INVALID/UNPROVEN status model. The compiler records theorem status in HIR (currently UNPROVEN, W0301) because no proof-term surface syntax exists yet. 26 kernel tests.
- **2026-12-23 - M10:** QPT surface syntax and elaboration implemented: proposition syntax (atoms declared by `prop` parameters), proof statements mapping to kernel rules (`assume`, `exact`, `intro`, `apply`, `split`, `first`, `second`, `left`, `right`, `cases`, `trivial`, `absurd`), a dedicated elaborator outside the kernel (name resolution to de Bruijn indices, context scoping and restoration), and kernel-driven status recording in HIR (VERIFIED / INVALID / UNPROVEN). 15 elaboration tests; theorem goldens updated.
- **2026-12-23 - M11:** QRE explanation engine implemented: structured kernel errors (`ExpectedShape` instead of display strings), module attribution on theorem reports (`ModuleId`), per-statement proof provenance (`ProofEvent` with span, goal, term and active assumptions), deterministic explanations for VERIFIED / INVALID / UNPROVEN, kernel rejections and elaboration failures, conservative unverified suggestions, and `quintry check [--explain] <file>` with the flag accepted before or after the file. Explanations go to stderr and never change statuses, stdout or exit codes; 12 CLI integration tests plus QRE unit tests.
- **2026-12-23 - Ergonomics:** concise syntax over existing constructs: `for` over integer ranges (`a..b`, `a..=b`) with the end bound evaluated once and `continue` safe, `loop`, `if let` / `while let`, and compound assignment (`+= -= *= /= %=`). All desugar before MIR (parser for `loop`/`let`/compound assignment, a real HIR `For` lowered to an explicit CFG), so typing, ownership, borrow checking, diagnostics and Cranelift lowering are unchanged. `for`, `in` and `loop` are now reserved keywords. Parser/typeck/interpreter tests plus interpreter-vs-native differential tests; golden fixtures added. Program I/O (`print`, `input`, interpolation) remains future work: it needs a runtime standard library and a native `Text` representation, so it is not silently emulated.
- **2026-12-23 - Roadmap + first runtime slice:** `docs/ROADMAP.md` maps the four defining characteristics (readability, systems capability, iteration speed, integrated verification) to milestones with acceptance criteria. First slice implemented: `print`/`println` statements for `Int`/`Bool`, lowered to a MIR `Print` statement and native runtime calls, with identical interpreter/native output. String output awaits native `Text` (ROADMAP S1/R2), the keystone for the std library.
- **2026-12-23 - Native Text foundation:** `Text` is now a native scalar pointer to an immutable length-prefixed UTF-8 buffer (DESIGN.md §19). Literals live in the JIT data section; `Text + Text` allocates in a thread-local arena cleared per run (no per-value frees, so no double frees; documented trade-off until drop elaboration). `Text` stays non-`Copy`: moves are checkable, while `print`, `==`/`!=` and `+` read their operands. Interpreter and Cranelift agree on output bytes, values and UTF-8; aggregate fields, function parameters/returns, borrows and `main() -> Text` are covered. Runtime ABI: `quintry_rt_print_text`, `quintry_rt_text_eq`, `quintry_rt_text_concat`.
- **2026-12-23 - 1.0 CI + CLI foundation:** GitHub Actions workflow for Linux (fmt, clippy, tests, static-musl release, packaging) and Windows (tests, static-CRT release, packaging). CLI grew `--help`, `--version` (from Cargo metadata), `new` (project scaffolding), project-aware `check`/`build`/`run`, and a minimal `quintry.toml` manifest parser (`src/project.rs`). `build` writes Cranelift IR to `build/<stem>.clif`; standalone executables need an AOT object/linker backend and are documented as unsupported. 11 new CLI integration tests and 6 manifest unit tests; getting-started guide added.
- **2026-12-23 - R4 contracts and verification:** `requires`/`ensures` are now verified, not decorative. Multiple clauses are supported (all `requires` are assumptions, each `ensures` is an obligation); `result` is post-only; contract expressions are type-checked, must be `Bool` and are rejected if they mutate (`E1008`). Obligations abstract host expressions into QPT propositions with state-aware atom identity (a mutated local can never bridge pre/post), an untrusted bounded prover proposes kernel terms, and QPT alone decides: `VERIFIED`, `INVALID` (kernel-accepted refutation or rejected proof, `E1007`) or `UNPROVEN` (`W0302`). QRE explains obligations (`explain_contract`) without changing statuses. Contracts never produce runtime checks. 19 contract/typeck tests, prover unit tests, QRE tests and CLI tests; docs updated.
- **2026-12-24 - R4.1 soundness audit:** corrected contract status classification: a QPT-rejected candidate proof is no longer reported as `INVALID` (a failed attempt is not a counterexample). `INVALID` now requires a QPT-accepted refutation of the goal; `VERIFIED` requires a QPT-accepted proof; everything else is `UNPROVEN`. The decision is a pure two-outcome function with regression tests for all transitions. Also added: de Bruijn substitution tests under binders, a kernel test proving malformed indices are rejected, vacuous-outcome detection/explanation when QPT proves `⊥` from the preconditions, and QRE wording that distinguishes rejected attempts from accepted refutations.
- **2026-12-24 - R4.2 call-site preconditions:** calls to contracted functions now generate precondition obligations. The callee's clause is substituted with the actual arguments over HIR (identity-based, capture-free, shadowed locals disambiguated), then checked by QPT under flow-sensitive caller facts (preconditions, dominating branch/loop conditions) that are killed on assignment, mutable borrow, move or `&mut` argument. New diagnostics: `E1009` (refuted precondition), `W0303` (unproven), `E1010` (statement-like contract form). Vacuous verification is now completed by a kernel-checked `⊥E` goal proof, so an inconsistent precondition set can never fall through to `INVALID`. QRE explains call-site obligations with callee/contract attribution while copying the status. 9 call-site semantic tests, 2 QRE tests, 1 CLI test.
- **2026-12-24 - Standalone executables (AOT):** `quintry build` now emits a native executable. A `cranelift-object` backend reuses the JIT's CLIF translation; a C-ABI `quintry_main` wrapper plus a Rust shim provide the process entry, and `rustc` drives the final link against the runtime archive (now a separate `quintry-rt` crate shipped next to the compiler). Verified end-to-end on Linux x86_64 and Windows x86_64 (MSVC, static CRT): generated projects build and the resulting executables run.
- **2026-12-24 - Program input:** `input() -> Text` (contextual builtin) lowered to MIR `Rvalue::Input`; interpreter reads stdin, native/AOT calls `quintry_rt_input_text` (arena-backed). EOF yields empty text, read errors use the runtime error channel. UTF-8 and both engines covered by CLI tests, including the AOT executable.
