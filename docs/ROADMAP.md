# Quintry Roadmap - the four defining characteristics

**Status:** living document, 2026-12-23.

The four characteristics are the product definition:

1. Python-like readability.
2. C/Rust-level systems capabilities.
3. Fast compilation and development iteration.
4. Integrated formal verification.

This document maps each one to concrete milestones with acceptance criteria.
It is deliberately honest about the current state: a characteristic counts as
satisfied only when its acceptance criteria are demonstrated by tests.

Legend: **done** - implemented and tested; **partial** - some of it exists;
**planned** - designed but not implemented.

| Pillar | Today | Blocking gap |
| --- | --- | --- |
| 1 Readability | **partial** | string output works; no interpolation or collections |
| 2 Systems | **partial** | native `Text` foundation exists; no std library, FFI, concurrency |
| 3 Iteration | **partial** | no incremental builds, LSP, debugger, package manager |
| 4 Verification | **partial** | small kernel logic; contracts not connected to QPT |

Invariants every milestone must keep:

- QPT is the sole authority on proof validity; QRE explains but never decides.
- Sugar lowers to existing representations (no second runtime, no dynamic
  dispatch, no hidden allocation).
- Static typing, ownership and borrowing stay enforced; no Python semantics.
- Claims require measurements or executed tests.

## Pillar 1 - Python-like readability (R)

Already available: expression-oriented blocks, `for` over ranges, `loop`,
`if let` / `while let`, compound assignment, `print`/`println` for `Int`/`Bool`.

| Id | Milestone | State |
| --- | --- | --- |
| R1 | Output statements (`print`, `println`) | **done** (`Int`, `Bool`, `Text`) |
| R2 | Native `Text` + printing strings + interpolation | **done** (printing, `{name}`/`{name.field}` holes, `to_string`) |
| R3 | String library (`to_string`, concat, compare, split, ...) | planned |
| R4 | Collections (arrays, `Vec`-like) and `for` over them | planned |
| R5 | Input (`input_int`, `input_text`) with explicit errors | **partial**: `input() -> Text` done |

R2 acceptance: `print("x = {n}")` compiles to direct runtime writes with no
intermediate allocation, in both engines. R4 acceptance: `for item in items`
works over a growable collection with no iterator object at runtime.

Braces and semicolons stay: they are explicit, tooling-friendly and already
established. Readability comes from expressive constructs, not from removing
structure.

## Pillar 2 - Systems capabilities (S)

| Id | Milestone | State |
| --- | --- | --- |
| S1 | Native `Text` representation (values, constants, ABI) | **partial**: pointer-sized UTF-8 buffers, literals + arena concat; drop/ownership of heap Text pending |
| S2 | Standard library: `io`, `fs`, `math`, `text`, collections | planned |
| S3 | FFI / `extern` / audited `unsafe` boundary | planned |
| S4 | Concurrency (threads or async) | planned (design required) |

S1 is the keystone: it unblocks R2/R3/R5 and string-processing systems code.
It needs an ownership story (owned `Text` requires drop elaboration, which the
language does not have yet), so it is an explicit architectural decision.

S2 acceptance: a program can read a file, process its text and write output.

## Pillar 3 - Fast iteration (I)

Evidence so far: `quintry check` is roughly 3-5x faster than `rustc` on a
synthetic 1000-function file (117 ms vs 567 ms), using Cranelift rather than
LLVM. That is indicative, not a benchmark suite.

| Id | Milestone | State |
| --- | --- | --- |
| I1 | Benchmark harness for compiler timings | planned |
| I2 | Incremental compilation (query cache, conservative proof cache) | planned |
| I3 | LSP + VS Code extension (grammar from GRAMMAR.md) | planned |
| I4 | Debugger integration and package manager | planned |

I2 must hash every assumption into a cached proof result; a wrong cache hit is
worse than a slow build.

## Pillar 4 - Integrated formal verification (V)

Already available: QPT kernel (sole authority), surface proof syntax,
VERIFIED/INVALID/UNPROVEN statuses, QRE explanations with provenance and
conservative suggestions, structured kernel errors.

| Id | Milestone | State |
| --- | --- | --- |
| V1 | Kernel logic: equality/arithmetic atoms, quantifiers, induction | planned |
| V2 | Contracts (`requires`/`ensures`) elaborated into QPT obligations | planned |
| V3 | Program-logic bridge (state, Hoare-style obligations) | planned |
| V4 | Counterexample / failure evidence surfaced through QRE | planned |

V2 is the shortest path to user-visible value: the host language already
parses contracts, and QPT can already check propositional proofs.

## Recommended sequence

```text
S1 (native Text) ──▶ R2 (string print/interp) ──▶ S2/R3/R5 (stdlib)
        │
        └──▶ V2 (contracts)  (independent of Text)
I1 (benchmarks) ──▶ I2 (incremental) ──▶ I3 (LSP)
```

Start with S1+R2 and V2: they are independent, each unlocks a pillar, and both
fit the existing architecture without changing the trusted kernel.
