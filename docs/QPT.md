# QPT - Quintry Proof Theory

**Status:** M11 + R4 - the trusted kernel, the surface proof syntax, QRE
explanations and contract obligations are implemented.

## 1. Purpose and principle

QPT is Quintry's formal reasoning and proof-checking subsystem. It decides
whether a proof object establishes a proposition under explicitly defined
inference rules.

> The kernel decides validity. The reasoning engine explains it. AI proposes
> proofs but never determines whether they are correct.

QPT does **not** provide dependent type theory, Lean-style proving, or
complete formal verification. It is a small, auditable foundation.

## 2. Trusted computing base

The trusted core is the `qpt` crate (`crates/qpt`):

- `Prop` (propositions), `Term` (proof terms), `Context`, and the checker in
  `kernel.rs`.
- No dependencies, no `unsafe` (`#![forbid(unsafe_code)]`), no network or
  filesystem access, no AI or external proof service.
- Deterministic checking with an explicit recursion limit (`Limits`).

Parsing, elaboration, diagnostics and explanations live outside the kernel and
cannot authorize a proof. QRE (the reasoning engine, M11) consumes kernel
results and may only explain them: it never assigns or changes a status.

## 3. Logical foundation

Intuitionistic natural deduction with the judgment

```text
Γ ⊢ p
```

"under the assumptions in context `Γ`, proposition `p` has a valid proof".

Terminology (kept distinct):

| Concept | Meaning |
| --- | --- |
| Proposition | A syntactic statement that may or may not have a proof (`⊤ ⊥ ∧ ∨ →`) |
| Proof | An explicit proof term that the kernel checks |
| Assumption | A proposition introduced into the context (`Γ`) |
| Proof obligation | A proposition the compiler asks to be proven |
| Failed proof attempt | A proof term the kernel rejects |

Propositions are **not** host boolean expressions: `⊤` is not `true`, and `A ∨ B` is not an `Int` operation.

## 4. Proposition representation

```rust
enum Prop {
    True,                     // ⊤
    False,                    // ⊥
    Atom(String),             // a named atomic proposition
    And(Box<Prop>, Box<Prop>), // A ∧ B
    Or(Box<Prop>, Box<Prop>),  // A ∨ B
    Imp(Box<Prop>, Box<Prop>), // A → B
}
```

Atoms are opaque to the kernel: two atoms are equal exactly when their names
are equal, and no rule proves one from anything else. The elaborator resolves
names through an explicit proposition environment (theorem parameters of type
`prop`) before they reach the kernel.

## 5. Proof-term representation

```rust
enum Term {
    Var(u32),                  // assumption; de Bruijn index, 0 = innermost
    TrueIntro,                 // ⊤I
    FalseElim(Box<Term>),       // ⊥E
    AndIntro(Box<Term>, Box<Term>),  // ∧I
    AndElimLeft(Box<Term>),     // ∧E₁
    AndElimRight(Box<Term>),    // ∧E₂
    OrIntroLeft(Box<Term>),     // ∨I₁
    OrIntroRight(Box<Term>),    // ∨I₂
    OrElim(Box<Term>, Box<Term>, Box<Term>), // ∨E
    ImpIntro(Box<Term>),        // →I
    ImpElim(Box<Term>, Box<Term>), // →E
}
```

Every constructor corresponds to exactly one rule; there is no metadata
channel (no confidence, no explanation, no "valid" flag) through which an
external claim could influence acceptance.

## 6. Inference rules

Implemented:

```text
Γ ⊢ p            (p at de Bruijn index n)          Γ, A ⊢ body : B
──────────── var                          ───────────────────── →I
Γ ⊢ #n : p                                     Γ ⊢ →I(body) : A → B

Γ ⊢ f : A → B    Γ ⊢ a : A    Γ ⊢ pair : A ∧ B    Γ ⊢ pair : A ∧ B
─────────────────────── →E   ─────────────── ∧E₁  ─────────────── ∧E₂
     Γ ⊢ f a : B              Γ ⊢ ∧E₁(pair) : A    Γ ⊢ ∧E₂(pair) : B

Γ ⊢ l : A    Γ ⊢ r : B        Γ ⊢ p : A            Γ ⊢ p : B
────────────────── ∧I        ───────── ∨I₁        ───────── ∨I₂
Γ ⊢ ∧I(l,r) : A∧B             Γ ⊢ p : A∨B          Γ ⊢ p : A∨B

Γ ⊢ d : A∨B    Γ,A ⊢ l : C    Γ,B ⊢ r : C
────────────────────────────────────── ∨E
           Γ ⊢ ∨E(d,l,r) : C

──────── ⊤I      Γ ⊢ p : ⊥
Γ ⊢ ⊤I : ⊤      ────────── ⊥E
                 Γ ⊢ ⊥E(p) : C
```

Planned (not implemented): equality and rewriting, quantifiers, induction,
dependent propositions, atoms with theories, normalization.

## 7. Context implementation

`Context` is a stack of assumptions (`Vec<Prop>`). Assumptions are addressed
by de Bruijn index - a stable structural identity - so duplicate propositions
can never create ambiguous references. Shadowing means "nearest assumption
wins": index 0 is always the most recently introduced assumption.

`→I` and `∨E` extend the context, check, and restore it in all cases,
including errors.

## 8. Bidirectional checking

Introduction forms are checked against an expected proposition; elimination
forms are inferred and then compared:

- check: `⊤I`, `→I`, `∧I`, `∨I₁/₂`, `⊥E`, `∨E`
- infer: `Var`, `→E`, `∧E₁/₂`

Consequence: the scrutinee of `∨E` and the premises of eliminations must be
inferable (typically assumptions or other eliminations). An introduction form
in such a position is rejected (`NotInferable`).

## 8.1 Surface syntax (M10)

The source syntax is elaborated into kernel terms by an untrusted elaborator
(`crates/qsc/src/sema/elaborate.rs`); it is documented in GRAMMAR.md §11.
Summary:

```q
theorem identity(A: prop): A -> A {
    intro a: A {
        exact a;
    }
}
```

| Statement | Kernel term |
| --- | --- |
| `exact h;` | `Var(index of h)` |
| `intro h: A { body }` | `ImpIntro(body)` |
| `apply f(a);` | `ImpElim(Var(f), Var(a))` |
| `split { l } { r }` | `AndIntro(l, r)` |
| `first(h);` / `second(h);` | `AndElimLeft(h)` / `AndElimRight(h)` |
| `left { body }` / `right { body }` | `OrIntroLeft(body)` / `OrIntroRight(body)` |
| `cases h { a: A => { l }, b: B => { r } }` | `OrElim(h, l, r)` |
| `trivial;` | `TrueIntro` |
| `absurd(h);` | `FalseElim(h)` |
| `assume h: A;` | extends the initial context |

`exact` does not compare types: a term that elaborates can still be rejected
by the kernel (`INVALID`). Named assumptions resolve to the nearest binding and
are translated into de Bruijn indices.

## 9. Normalization

Not implemented in M9. Proof terms are checked as given; there is no rewriting
engine and therefore no nontermination risk from normalization. Adding it
later must not change acceptance semantics.

## 10. Verification statuses

| Status | Meaning |
| --- | --- |
| `VERIFIED` | The kernel accepted a proof object. |
| `INVALID` | A proof object was provided and the kernel rejected it. |
| `UNPROVEN` | No accepted proof is available - including "no proof provided". |

Missing proofs are never classified as invalid, and AI confidence is never a
status. `verify(context, proposition, Option<&Term>, limits)` implements the
classification.

## 11. Compiler integration

- The compiler depends on `qpt` and records each theorem's status in HIR
  (`HirTheorem::status`).
- Since M10, theorems carry explicit QPT propositions and proofs; the
  elaborator translates them and the kernel decides the status. Missing proofs
  are `UNPROVEN` (`W0301`), kernel rejections are `INVALID` (`E1006`), and
  accepted proofs are `VERIFIED`.
- Contracts (`requires`/`ensures`) are type-checked and verified
  propositionally (see §11.2); unsupported reasoning stays `UNPROVEN`.
- The kernel does not depend on Cranelift or the interpreter, and native/MIR
  execution is never the authority on theorem validity.

## 11.1 QRE reasoning engine (M11)

QRE (`crates/qsc/src/qre/`) is the untrusted explanation layer between QPT and
the user:

```text
QPT kernel ──▶ theorem report ──▶ QRE ──▶ explanation + suggestion
  decides        (status, error,      (copies status,
  validity        provenance)          never assigns it)
```

Responsibilities:

- Explain `VERIFIED`, `INVALID` and `UNPROVEN` outcomes, kernel rejection
  reasons (with `ExpectedShape`-structured errors), and elaboration failures.
- Attribute explanations to the declaring module, theorem and source span.
- Use recorded proof provenance (`ProofEvent`: per-statement span, goal,
  elaborated term and active assumptions) to locate the failing statement.
  When provenance is missing, fall back to the theorem-level kernel error.
- Produce deterministic, conservative suggestions derived from structured
  errors. A suggestion is labeled "not verified": it is never a guaranteed fix
  and never a proof.

Boundaries:

- QRE cannot authorize a proof, override a kernel error, or turn `UNPROVEN`
  into `VERIFIED`; the status in an explanation is copied from the report.
- Provenance is re-checked only through the public QPT API with the exact
  recorded context, goal and term - QRE never re-implements kernel rules.
- QRE is not part of the trusted computing base.

The CLI surface is `quintry check [--explain] <file>` (the flag may appear
before or after the file). Explanations are diagnostics on stderr; stdout,
exit codes and normal checking are unchanged when `--explain` is absent.

## 11.2 Contract obligations (R4)

Function contracts (`requires`/`ensures`, GRAMMAR.md §15) are turned into QPT
problems by an untrusted obligation generator (`sema/contracts.rs`):

- each `requires` clause is abstracted into an assumption;
- each `ensures` clause is abstracted into a goal, checked in the context of
  all assumptions;
- Boolean structure is preserved; every other predicate becomes an opaque
  atom, with `pre:`/`post:` state tags whenever a referenced local may change;
- a bounded deterministic prover searches for a kernel proof term, and
  `qpt::verify` alone decides whether it is accepted;
- a rejected candidate proof is **not** a counterexample: it never makes the
  obligation `INVALID`;
- if the goal is not verified, a proof of the negation is attempted; a
  kernel-accepted refutation makes the obligation `INVALID`;
- otherwise the obligation is `UNPROVEN`.

The prover is not trusted: it can only submit terms built from kernel
constructors, and a rejected term is never retried as if it had succeeded.
QRE (`explain_contract`) explains the recorded obligation and cannot change
its status.

Limitations: the kernel's logic has no arithmetic, equality theory,
quantifiers or induction, so contracts mentioning those stay `UNPROVEN`
unless their Boolean structure alone suffices. Call-site precondition
discharge is future work.

## 12. Known limitations

- The kernel's logic has no equality, arithmetic, quantifiers or induction, so
  host-language propositions such as `a == a` cannot be expressed in it yet.
- Proofs are explicit natural-deduction terms: there are no tactics and no
  automated search. QRE explains results and suggests repairs, but it does not
  repair proofs itself.
- `exact` relies on the kernel for type comparison; other statements are
  goal-directed and reject shape mismatches during elaboration.
- Contract verification is propositional: preconditions are assumed at the
  callee (call-site discharge is not implemented) and the kernel cannot reason
  about arithmetic, equality, quantifiers or induction.
- Atom theories and a bridge from host expressions to QPT propositions are
  future work.

### 11.3 Call-site preconditions (R4.2)

Calls to contracted functions are checked too: each `requires` clause becomes
an obligation at the call, with the callee's parameters substituted by the
actual arguments. The caller's valid facts (preconditions, dominating branch
and loop conditions) are the assumptions; facts are discarded whenever a local
they mention may have changed. QPT again decides: an accepted proof is
`VERIFIED`, an accepted refutation is `INVALID`, and everything else is
`UNPROVEN`. A refuted precondition is `E1009`, an unproven one is `W0303`.

Path sensitivity is limited to the structured control flow of the caller;
constants and arithmetic are not evaluated, so many true preconditions remain
`UNPROVEN` until the kernel gains a theory for them.
