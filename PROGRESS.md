# PICO progress

Use make lean for the port and python3 benchmarks/check.py for a fresh audit.

- Reference compiled. See spec/dependencies.dot and spec/theorem-mapping.csv.
- Lean Phase 1 verified, 32 Helpers, 7 ViewpointAdaptation and 7 Subtyping results.
  Syntax has no named proofs.
- Lean Phase 2 verified, all 49 Typing results. Phase 3 has all 16 Reachability results. All 20 Bigstep results verified. All 57 Properties results verified. Phase 4 verified, including preservation_pico and well_typed_no_mutation_exp. Phase 5 has abstract and concrete state preservation. Readonly and transitive state preservation verified with frame labels.
- Existing AnTT and other pilots have not been re-audited.
- F* follows the other six systems. No F* executable found on PATH.
