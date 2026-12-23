# QUINTRY

## Programming Language Engineering Specification

### Project Codename: Quintry

## 1. Core Philosophy

Quintry is a programming language designed primarily for AI-assisted software development while remaining fully usable and understandable by human programmers.

Its central philosophy is:

- Human-readable.
- Machine-verifiable.
- AI-readable.
- Machine-efficient.
- Formally reasoned.
- Designed for rapid development and iteration.

Quintry aims to combine the performance-oriented philosophy of Rust with the formal reasoning and proof capabilities of Lean.

However, Quintry must not simply become a Rust or Lean clone.

It should establish its own language design, compiler architecture, verification system, and development philosophy.

The language must prioritize correctness without unnecessarily sacrificing development speed.

## 2. Primary Objectives

Quintry must provide:

1. High-performance compiled execution.
2. Strong static typing.
3. Memory safety.
4. Explicit ownership and resource management.
5. Formal verification capabilities.
6. AI-readable diagnostics.
7. Structured reasoning feedback.
8. Fast compilation and incremental builds.
9. Predictable runtime behavior.
10. A clear separation between verified and unverified code.

The language should support systems programming, application development, scientific computing, simulations, and AI-assisted software engineering.

## 3. Language Architecture

Develop Quintry using Rust as its implementation language.

Do not implement the language directly in assembly.

The compiler should initially use an established code-generation backend to accelerate development.

Proposed architecture:

```text
Quintry/
│
├── compiler/
│   ├── lexer/
│   ├── parser/
│   ├── ast/
│   ├── semantic/
│   ├── type_system/
│   └── compiler/
│
├── ir/
│   ├── hir/
│   ├── mir/
│   └── optimization/
│
├── verifier/
│   ├── type_checker/
│   ├── ownership/
│   ├── invariants/
│   └── verification/
│
├── qpt/
│   ├── syntax/
│   ├── elaborator/
│   ├── core/
│   ├── kernel/
│   ├── normalization/
│   └── tactics/
│
├── qre/
│   ├── claim_extraction/
│   ├── reasoning_analysis/
│   ├── counterexamples/
│   ├── diagnostics/
│   └── feedback/
│
├── codegen/
│   ├── cranelift/
│   └── llvm/
│
├── runtime/
│
├── standard_library/
│
└── tests/
```

This architecture is provisional and should evolve according to actual engineering requirements.

Avoid creating empty abstractions or unnecessary modules simply to match the directory structure.

## 4. Compiler

Build a modular compiler pipeline:

```text
Source Code
    |
    v
Lexer
    |
    v
Parser
    |
    v
Abstract Syntax Tree
    |
    v
Semantic Analysis
    |
    v
Type Checking
    |
    v
High-Level IR
    |
    v
Middle-Level IR
    |
    v
Verification
    |
    v
Optimization
    |
    v
Code Generation
    |
    v
Executable
```

The compiler must produce precise diagnostics.

Diagnostics should contain:

- Error classification.
- Source location.
- Expected behavior.
- Actual behavior.
- Explanation.
- Relevant assumptions.
- Suggested corrections when possible.

Do not make diagnostics dependent on AI-generated explanations.

The compiler must remain authoritative.

## 5. Quintry Proof Theory (QPT)

QPT is Quintry's formal reasoning and proof-checking subsystem.

Its purpose is to establish whether mathematical propositions and program properties have valid proofs within the implemented logic.

The system should progressively support:

- Propositions as types.
- Lambda calculus.
- Dependent function types.
- Dependent pair types.
- Inductive types.
- Equality reasoning.
- Pattern matching.
- Proof construction.
- Proof checking.
- Normalization.

Implement a small trusted proof-checking kernel.

The kernel must independently validate proof terms rather than trusting the AI that generated them.

Begin with a manageable type theory and expand incrementally.

Do not attempt to implement an advanced dependent type system before establishing a reliable foundational kernel.

## 6. Quintry Reasoning Engine (QRE)

QRE is responsible for explaining why proposed reasoning, code, or proofs fail.

It must distinguish between:

### VERIFIED

The relevant property has been established under the stated assumptions.

### INVALID

The property has been disproven or a concrete contradiction has been identified.

### UNPROVEN

There is insufficient evidence to establish the property.

QRE should identify:

- Which claim failed.
- Why the reasoning was insufficient or incorrect.
- Which assumptions were violated.
- What evidence is missing.
- Whether a counterexample exists.
- What could be changed to resolve the issue.

QRE must never invent a proof or claim that something has been verified without confirmation from the appropriate verification subsystem.

## 7. AI Integration Philosophy

Quintry is designed to support AI as a first-class development participant.

However, AI must not be treated as an authoritative source of correctness.

AI may:

- Generate code.
- Suggest architectural improvements.
- Construct proofs.
- Analyze compiler errors.
- Propose optimizations.
- Generate tests.
- Explain reasoning.
- Revise code based on structured feedback.

AI must not independently declare code formally verified.

The compiler and trusted verification components determine correctness.

The AI should receive machine-readable diagnostic information so it can understand failures and make targeted corrections.

## 8. Performance and Build System

Compilation speed and executable performance are separate engineering objectives.

Quintry must optimize both.

Prioritize:

- Incremental compilation.
- Dependency-aware recompilation.
- Compilation caching.
- Parallel compilation where practical.
- Efficient intermediate representations.
- Proof-result caching with sound invalidation.
- Efficient optimization passes.

A small source-code change should not require rebuilding the entire project when its dependencies and verification assumptions remain unchanged.

Never compromise correctness for compilation speed.

## 9. Memory Safety

Quintry should investigate an ownership-based memory management system inspired by Rust.

The system should prevent:

- Use-after-free.
- Data races.
- Invalid references.
- Double-free errors.
- Unsafe aliasing.

Memory management should be explicit enough for systems programming without making ordinary development unnecessarily difficult.

Unsafe operations, if supported, must be clearly identified and appropriately isolated.

## 10. Development Principles

Follow these rules throughout implementation:

1. Understand the architecture before implementing components.
2. Prefer simple, composable systems.
3. Avoid unnecessary dependencies.
4. Do not introduce abstractions without a concrete requirement.
5. Write tests for foundational components.
6. Keep the trusted verification kernel small.
7. Document architectural decisions.
8. Preserve clear module boundaries.
9. Avoid premature optimization.
10. Never claim a feature works without testing it.

When encountering architectural uncertainty, present the alternatives and their trade-offs instead of silently making major decisions.

## 11. Implementation Roadmap

Develop Quintry incrementally.

### Phase 1 - Language Foundation
- Lexer.
- Parser.
- AST.
- Basic expressions.
- Variables.
- Functions.
- Primitive types.
- Basic type checking.

### Phase 2 - Compiler
- Intermediate representation.
- Semantic analysis.
- Code generation.
- Executable output.
- Basic standard library.

### Phase 3 - Advanced Type System
- Algebraic data types.
- Pattern matching.
- Generics.
- Ownership.
- Borrow checking.

### Phase 4 - QPT
- Foundational type theory.
- Proof terms.
- Type checking.
- Trusted kernel.
- Basic theorem proving.

### Phase 5 - QRE
- Structured diagnostics.
- Reasoning feedback.
- Counterexample support.
- Proof failure explanations.

### Phase 6 - AI Integration
- Machine-readable compiler interface.
- AI code generation.
- Proof assistance.
- Automated correction workflows.

### Phase 7 - Optimization
- Incremental compilation.
- Parallel compilation.
- Caching.
- Advanced optimization.
- Performance benchmarking.

## 12. Immediate Assignment

Do not attempt to implement the entire language immediately.

First:

1. Inspect the development environment.
2. Establish the project structure.
3. Research suitable compiler backend options.
4. Propose the initial language grammar.
5. Define the initial type system.
6. Define the compiler's intermediate representation.
7. Identify foundational dependencies.
8. Produce an implementation plan.
9. Identify architectural risks.
10. Wait for architectural approval before beginning major implementation.

The first milestone is a working Quintry compiler capable of parsing, type-checking, and compiling a small program.

Every subsequent feature must build upon a tested foundation.

---

# Final Design Principle

Quintry is not intended to make AI unquestionable.

It is intended to make AI-assisted programming more accountable, explainable, and verifiable.

The AI proposes.

The compiler analyzes.

The verifier checks.

The reasoning engine explains.

The human remains in control.

---

# Implementation status

- **M9:** the QPT trusted kernel is implemented as the dependency-free `qpt`
  crate (intuitionistic natural deduction over `⊤ ⊥ ∧ ∨ →` with explicit proof
  terms and a bidirectional checker). The theorem/proof surface syntax is
  still provisional, so theorem declarations are reported as `UNPROVEN`.
  See `docs/QPT.md`.
- **M10:** QPT surface syntax (propositions and explicit proofs) is elaborated
  into kernel terms; kernel-accepted theorems are `VERIFIED`, kernel-rejected
  proofs are `INVALID`, and missing proofs remain `UNPROVEN`.
