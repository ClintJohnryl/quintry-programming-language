# QPT - Quintry Proof Theory

**Status:** M9 - the trusted kernel is implemented. The surface proof-term
syntax is not.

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
cannot authorize a proof. QRE (the reasoning engine) is future work and may
only explain kernel results.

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
    True,                    // ⊤
    False,                   // ⊥
    And(Box<Prop>, Box<Prop>), // A ∧ B
    Or(Box<Prop>, Box<Prop>),  // A ∨ B
    Imp(Box<Prop>, Box<Prop>), // A → B
}
```

Atoms are deliberately absent: the kernel has no equality, quantifiers or
induction yet, so there is nothing to treat as atomic.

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
- No proof-term surface syntax exists yet, so every theorem is `UNPROVEN`
  (`W0301`), never `INVALID`.
- Contracts (`requires`/`ensures`) are type-checked but not verified; they are
  `UNPROVEN` obligations and are not yet connected to QPT.
- The kernel does not depend on Cranelift or the interpreter, and native/MIR
  execution is never the authority on theorem validity.

## 12. Known limitations

- No surface proof-term syntax: proofs cannot currently be written in Quintry
  source, so no theorem can become `VERIFIED` from source yet.
- The kernel's logic has no equality, arithmetic, quantifiers or induction, so
  host-language propositions such as `a == a` cannot be expressed in it yet.
- No tactic framework, no automated search, no proof explanation (QRE).
- No contract verification.
- Proposition atoms and a bridge from host expressions to QPT propositions
  are future work.
