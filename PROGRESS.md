# PICO progress

Lean 4.37.0 checks all five requested milestones. The Rocq snapshot at
228ea9f remains unchanged. Coverage is by mathematical statement, with
the different readonly proof described in the [engineering log](benchmarks/engineering-notes.md).

| Milestone | Mapped results | Main checks |
|---|---:|---|
| Foundations | 46 | Syntax, helpers, viewpoint adaptation, subtyping |
| Static semantics | 49 | Lookup, typing, well-formedness, signature refinement |
| Dynamic semantics | 93 | Reachability, evaluation, runtime properties, expression preservation |
| Type soundness | 8 | preservation_pico and well_typed_no_mutation_exp |
| State preservation | 31 | Abstract, concrete, readonly and transitive state |
| Additional checks | 27 | Execution confinement and 16 examples and regressions |
| Total | 254 | Plus 78 Lean-specific auxiliary results |

## Coverage boundaries

The [inventory](spec/theorem-mapping.csv) covers 597 named results in 39
Rocq files. The [import graph](spec/dependencies.dot) points from prerequisite
to consumer. The [rendered graph](spec/dependencies-reduced.svg) omits
transitively redundant edges.

Lean covers 18 of the 20 entries in the Rocq public manifest, including
every top-level theorem listed in the Rocq README. Two public results about
the reference proof machinery have no direct counterpart in this port.

- PotentialCapability.successful_stmt_preserves_potential_history
- ProtectedFieldPreservation.successful_stmt_preserves_protected_field

The remaining 343 unmapped names consist of 317 results about capabilities,
histories, frames and their supporting constructions, plus 26 tactic-library
results. They are not claimed as translated. The alternative proof in
[FrameColors.lean](lean/Pico/FrameColors.lean) proves the state guarantees
without adding runtime rules or premises. Cross-system correspondence is
manually reviewed. No machine-checked equivalence between provers is claimed.

## Reproduction

Run from the repository root. The measurement scripts use macOS RSS units.

```sh
python3 spec/inventory.py
make lean
python3 benchmarks/compare-lean.py
python3 benchmarks/check.py
python3 benchmarks/measure-rocq.py
```

The last two commands refresh [results.csv](benchmarks/results.csv).
Rocq runs in a temporary copy. The Lean audit rejects unapproved axioms.
The 212 concrete adaptation equations are reduced by both native kernels.

## Other systems

Dafny 4.11.0 checks all 188 mapped results through Phase 3 and 212
adaptation equations. The breakdown is 46 foundations, 49 static semantics,
16 reachability, 20 big-step semantics and 57 runtime properties.
Phase 4 adds eight verified statements, including `preservation_pico` and
`well_typed_no_mutation_exp` (196 cumulative).
Phase 5 verifies abstract and concrete state preservation (202 cumulative).
Run `make dafny` or `python3 benchmarks/check-dafny.py` for the measured audit.
The existing AnTT, Agda and Isabelle/HOL work remains separate.
F* is scheduled after the other six systems. Its verifier was absent from PATH.
