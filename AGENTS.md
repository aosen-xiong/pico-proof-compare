# PICO Comparative Formalization

## Objective

Mechanize the same PICO calculus in seven verification systems:

- Rocq (reference implementation)
- Lean 4
- Rattle (AnTT)
- Agda
- Isabelle/HOL
- Dafny
- F* (after the other six systems)

The research objective is to compare proof engineering,
expressiveness, automation, maintainability, and verification
performance across systems.

## Repository organization

- rocq/       Reference mechanization
- lean/       Lean 4 mechanization
- antt/       AnTT mechanization
- agda/       Agda mechanization
- isabelle/   Isabelle/HOL mechanization
- dafny/      Dafny mechanization
- fstar/      F* mechanization
- spec/       Shared mathematical specification
- benchmarks/ Comparative evaluation

## General principles

1. Treat rocq/ as the authoritative mathematical reference.
2. Do not modify the reference mechanization.
3. Preserve the original syntax, semantics, typing rules,
   theorem statements, and assumptions.
4. Use idiomatic proof techniques in each system.
5. Do not mechanically reproduce Rocq proof scripts.
6. Allow alternative representations when justified.
7. Document every semantic or representational deviation.
8. Never weaken a theorem to make it easier to prove.
9. Never introduce unproved assumptions to bypass difficulties.
10. Check every completed proof with its native verifier.

## Prohibited shortcuts

- Lean: sorry, admit, unsound axioms.
- Rocq: Admitted, admit, additional axioms.
- Agda: postulate, holes, unsafe termination overrides.
- Isabelle: sorry, oops, additional axiomatizations.
- AnTT: proof holes and additional axioms.
- Dafny: assume, axiomatic lemmas, disabled verification.
- F*: admit, assume, lax checking, or disabled verification.

Standard foundational axioms and trusted libraries must be
documented separately.

## Implementation milestones

### Phase 1 — Foundations

- Syntax.v
- ViewpointAdaptation.v
- Subtyping.v
- Helpers.v

Prove all corresponding lemmas, including qualifier
subtyping transitivity and viewpoint-adaptation properties.

### Phase 2 — Static semantics

- Typing.v

Cover:
- Field and method lookup
- Inheritance
- Expression typing
- Statement typing
- Class-table well-formedness
- Method overriding
- Signature refinement

### Phase 3 — Dynamic semantics

- Bigstep.v
- Reachability.v
- Properties.v

Cover:
- Runtime configurations
- Heap well-formedness
- Expression evaluation
- Statement evaluation
- Determinism
- Runtime typing
- Expression preservation

### Phase 4 — Type soundness

- Preservation.v
- WFNOMutationEXP.v

Prove:
- preservation_pico
- well_typed_no_mutation_exp

### Phase 5 — State preservation

Port all necessary supporting developments and prove:

- abstract_state_preservation
- concrete_state_preservation
- readonly_state_preservation
- transitive_state_preservation

Follow the actual Rocq dependency graph whenever additional
supporting modules are required.

## Comparative evaluation

For each module and verification system, record:

- Specification lines of code
- Proof lines of code
- Number of definitions
- Number of lemmas
- Number of auxiliary lemmas
- Verification time
- Peak memory
- Trusted assumptions
- Automation techniques
- Representation choices
- Difficulties encountered

Keep toolchain installation time separate from proof checking.

Maintain:

- fstar/      F* mechanization
- spec/theorem-mapping.csv
- benchmarks/results.csv
- benchmarks/engineering-notes.md
- PROGRESS.md

## Development workflow

1. Inspect the corresponding Rocq development.
2. Identify mathematical definitions and dependencies.
3. Implement equivalent definitions.
4. Translate theorem statements.
5. Develop idiomatic proofs.
6. Run the native verifier.
7. Repair all errors.
8. Update theorem mappings and progress.
9. Commit each verified milestone.

Continue autonomously across milestones. Do not stop after
each individual lemma or module to request confirmation.

If blocked, document the precise technical obstruction and
continue with independent proof obligations.

Never claim a module is complete solely because theorem
names match or source files exist.
