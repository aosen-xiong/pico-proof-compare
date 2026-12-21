# Coverage of this checkpoint

The earlier Linux run had 347 declarations accepted, zero rejected and zero holes. Both kernels checked 6,440 items across 59 modules including dependencies. That run is recorded in dispatch-check.log.

All 20 named lemmas in Bigstep.v have checked counterparts. This includes expression and statement determinism, expression preservation, argument-list correspondence, and preservation of the runtime type of existing objects. The reachable relation and basic domain lemmas are in Bigstep.antt.

Safety.antt proves well_typed_field_write_no_mutation_exp for all four scopes. The recursion for no_mutation_given_preservation_and_frames explicitly takes two premises. Preservation CT needs preservation_pico. CallFrame CT needs the body typing and frame well-formedness part of typed_call_target. Calls.typed_call_has_wf_callee_frame supplies CallFrame CT. Preservation.antt supplies the successful-statement proof and verifies well_typed_no_mutation_exp. Strict and Immutable prove abstract and concrete state preservation. Readonly proves readonly and transitive state preservation using LabelProof.preserve_labels.

## Dispatch and target selection

Typing.antt and Dispatch.antt together cover all 49 named Typing.v lemmas. Dispatch.summarize gives one effective qualifier bound for a chain of overrides. Its weak relation allows identity at Lost for reflexive signature refinement. This auxiliary relation is used only to derive consequences of refinement. The original q_subtype and typing rules are unchanged. The summary tracks qualifier relationships, with separate proofs for base types, scope, and arity.

Targets.antt derives runtime signature refinement and scope equality, verifies the selected body has a typing derivation and proves typed_safe_call_runtime_no_mutable_roots. Calls.static_frame checks the values against the statically selected signature. Frames.refinement_preserves_callee_frame transfers that configuration to the dynamic signature. Calls.typed_call_target pairs it with the declaration and body typing.

The current macOS native check covers 677 declarations with zero holes, including Override, Frames and Calls. All modules added since the Linux run still need a Linux dual-kernel run.

## Named theorem inventory

The table counts reviewed mappings for each file, including examples and
regressions. A zero means the inventory has no mapped statement for that file.
The complete list is in [theorem-mapping.csv](../spec/theorem-mapping.csv).

| Rocq file | AnTT mappings | Reference results |
|---|---:|---:|
| AbstractStatePreservation.v | 7 | 7 |
| AuthorityCapability.v | 0 | 1 |
| AuthorityHistory.v | 0 | 23 |
| Bigstep.v | 20 | 20 |
| ComponentColoring.v | 0 | 13 |
| ConcreteState.v | 6 | 6 |
| ConcreteStatePreservation.v | 1 | 1 |
| ExecutionConfinement.v | 11 | 11 |
| ForwardCapabilityHistory.v | 0 | 37 |
| Helpers.v | 32 | 32 |
| LibTactics.v | 0 | 25 |
| LiveCapabilityStack.v | 0 | 49 |
| MutableCapability.v | 0 | 19 |
| ObjectCreationExamples.v | 3 | 3 |
| PotentialCapability.v | 0 | 1 |
| PotentialCapabilityAtomic.v | 0 | 47 |
| PotentialCapabilityCore.v | 0 | 31 |
| PotentialCapabilityPrivate.v | 0 | 23 |
| PotentialCapabilityRDMPop.v | 0 | 37 |
| PotentialCapabilityResume.v | 0 | 1 |
| Preservation.v | 6 | 6 |
| Properties.v | 57 | 57 |
| ProtectedFieldPreservation.v | 0 | 4 |
| ProtectionHistory.v | 0 | 27 |
| Reachability.v | 16 | 16 |
| ReadonlyHelper.v | 6 | 6 |
| ReadonlyNoMutation.v | 1 | 1 |
| ReadonlyStatePreservation.v | 7 | 7 |
| SemanticsRegression.v | 5 | 5 |
| Subtyping.v | 7 | 7 |
| Tactics.v | 0 | 1 |
| TransitiveStatePreservation.v | 3 | 3 |
| Typing.v | 49 | 49 |
| ViewpointAdaptation.v | 7 | 7 |
| WFNOMutationEXP.v | 2 | 2 |
| WatchedFrames.v | 0 | 4 |
| WellformednessRegression.v | 8 | 8 |
| Total | 254 | 597 |
