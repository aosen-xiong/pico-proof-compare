# PICO progress

Lean 4.37.0, Dafny 4.11.0, AnTT 3237c14, Agda 2.9.0, Isabelle2026 and F* 2026.12.20 each check all five requested milestones. The Rocq snapshot at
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
| Total | 254 | Plus 78 Lean, 95 Dafny, 208 AnTT, 226 Agda, 140 Isabelle and 38 F* auxiliary declarations |

## Coverage boundaries

The [inventory](spec/theorem-mapping.csv) covers 597 named results in 39
Rocq files. The [import graph](spec/dependencies.dot) points from prerequisite
to consumer. The [rendered graph](spec/dependencies-reduced.svg) omits
transitively redundant edges.

All six ports cover 18 of the 20 entries in the Rocq public manifest, including
every top-level theorem listed in the Rocq README. Two public results about
the reference proof machinery have no direct counterpart in these six ports.

- PotentialCapability.successful_stmt_preserves_potential_history
- ProtectedFieldPreservation.successful_stmt_preserves_protected_field

The remaining 343 unmapped names consist of 317 results about capabilities,
histories, frames and their supporting constructions, plus 26 tactic-library
results. They are not claimed as translated. The alternative proofs in
[FrameColors.lean](lean/Pico/FrameColors.lean),
[FrameColors.dfy](dafny/FrameColors.dfy),
[LabelProof.antt](antt/src/LabelProof.antt),
[LabelProof.agda](agda/LabelProof.agda), [LabelProof.thy](isabelle/LabelProof.thy) and [Pico.LabelProof.fst](fstar/Pico.LabelProof.fst) establish the state guarantees
without adding runtime rules or premises. Cross-system correspondence is
manually reviewed. No machine-checked equivalence between provers is claimed.

## Reproduction

Run from the repository root. The measurement scripts use macOS RSS units.

```sh
python3 spec/inventory.py
make lean
make dafny
python3 benchmarks/compare-lean.py
python3 benchmarks/check.py
python3 benchmarks/measure-rocq.py
python3 benchmarks/check-dafny.py
python3 benchmarks/check-ports.py
make isabelle-audit
make fstar-audit
python3 benchmarks/coverage.py
```

The measurement commands refresh [results.csv](benchmarks/results.csv).
Rocq runs in a temporary copy. The Lean audit rejects unapproved axioms.
The 212 concrete adaptation equations are reduced by both native kernels.

Dafny checks the same 212 equations with Boogie and Z3. Its audit verifies
the whole project, then checks each module in isolation with its dependencies
in scope. The sum of filtered verification batches must equal the whole run.
These counts include well-formedness obligations.

## Big-step semantics and the two public gaps

Rocq's SBS_Call rule evaluates the method body as a premise. Its caller
environment is available in that rule when the result is returned. The
evaluation judgment has no explicit control stack. The two public gaps
above use a separate stack of proof witnesses to reason about suspended
callers. The history theorem preserves the live history invariant. The
field theorem uses that invariant to preserve a field at a protected
location. Both quantify over admissible histories, including nonempty
stacks. The Lean, Dafny, AnTT and Agda proofs track frame labels instead. They prove
the four requested state results without establishing equivalence of
these two auxiliary invariants.

## Other systems

Agda 2.9.0 checks all five phases in safe mode, including 254 mapped
statements and 18 of the 20 public results. Run `make agda` and
`python3 benchmarks/check-ports.py --agda-only` for a clean measurement
make isabelle-audit
make fstar-audit
including the 212 adaptation equations and five additional reduction tests.

AnTT at 3237c14 checks 677 declarations in 34 modules on macOS arm64
with zero holes. The native checker verifies statement preservation, exclusion
of mutation exceptions, and all four state-preservation theorems. The AnTT
column records 254 reviewed mappings including 18/20 public statements.
See [coverage](antt/NEXT-STAGE.md) for the per-file mapping counts.
The proof uses nested frame labels and leaves the big-step judgment unchanged.
Run `make antt-native` locally. The second kernel requires Linux and has
only checked the earlier 347-declaration snapshot.

Isabelle2026/HOL verifies all five phases, with 254 mapped results and 18 of
20 public statements. All four state-preservation theorems are checked.
Like Lean, Dafny, AnTT and Agda, the proof uses nested frame labels in place
of the two Rocq history lemmas. The label invariant is external to the
unchanged big-step semantics. Run `make isabelle` for the Pico session or
`make isabelle-audit` for the 212 finite cases and measurements.

## F*

F* 2026.12.20 with Z3 4.13.3 checks Phase 1, including 46 mappings and
212 finite adaptation cases. Run `make fstar` or `make fstar-audit`.
Phase 2 adds 14 checked lookup and inheritance proofs (60 total).
Statement and expression typing, class-table well-formedness and dispatch add 11 checked results (71 total).
The 24 signature refinement results complete Phase 2 (95 total).
Phase 3 begins with 18 runtime results, including expression preservation (113 total).
Big-step statement determinism and runtime type persistence are checked (115 total).
Reachability adds all 16 mapped proofs and five computed tests (131 total).
Runtime properties add 53 results for receiver stability, assignment, dispatch and return typing (184 total).
HeapChange verifies all four remaining write and allocation results. Phase 3 is checked (188 total).
Phase 4 verifies preservation_pico and well_typed_no_mutation_exp with six supporting results (196 total).

F* verified abstract and concrete state preservation with 215 mapped results and 14 public results. The fresh audit passed all 212 adaptation cases.

F* verified all 17 mapped confinement statements and five readonly frame results. The fresh audit covers 237 results including 16 public statements.

F* verified the six mapped readonly and transitive results, bringing coverage to 243 statements including 18 public results.

The final F* audit includes 11 additional regression examples, 254 mapped results in total and all 212 adaptation equations. All six ports now share the same set of mapped statements.
