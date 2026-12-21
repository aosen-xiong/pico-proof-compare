# Coverage of this checkpoint

The earlier Linux run had 347 declarations accepted, zero rejected and zero holes. Both kernels checked 6,440 items across 59 modules including dependencies. That run is recorded in dispatch-check.log.

All 20 named lemmas in Bigstep.v have checked counterparts. This includes expression and statement determinism, expression preservation, argument-list correspondence, and preservation of the runtime type of existing objects. The reachable relation and basic domain lemmas are in Bigstep.antt.

Safety.antt proves well_typed_field_write_no_mutation_exp for all four scopes. The recursion for no_mutation_given_preservation_and_frames explicitly takes two premises. Preservation CT needs preservation_pico. CallFrame CT needs the body typing and frame well-formedness part of typed_call_target. Calls.typed_call_has_wf_callee_frame supplies CallFrame CT. Preservation.antt supplies the successful-statement proof and verifies well_typed_no_mutation_exp. Strict and Immutable prove abstract and concrete state preservation. Readonly proves readonly and transitive state preservation using LabelProof.preserve_labels.

## Dispatch and target selection

Typing.antt and Dispatch.antt together cover all 49 named Typing.v lemmas. Dispatch.summarize gives one effective qualifier bound for a chain of overrides. Its weak relation allows identity at Lost for reflexive signature refinement. This auxiliary relation is used only to derive consequences of refinement. The original q_subtype and typing rules are unchanged. The summary tracks qualifier relationships, with separate proofs for base types, scope, and arity.

Targets.antt derives runtime signature refinement and scope equality, verifies the selected body has a typing derivation and proves typed_safe_call_runtime_no_mutable_roots. Calls.static_frame checks the values against the statically selected signature. Frames.refinement_preserves_callee_frame transfers that configuration to the dynamic signature. Calls.typed_call_target pairs it with the declaration and body typing.

The current macOS native check covers 570 declarations with zero holes, including Override, Frames and Calls. All modules added since the Linux run still need a Linux dual-kernel run.

## Named theorem inventory

The following counts compare source names with public declarations. They do not mechanically verify cross-theory equivalence.

- AbstractStatePreservation.v — 7/7 matching names
- AuthorityCapability.v — 0/1 matching names
- AuthorityHistory.v — 0/23 matching names
- Bigstep.v — 20/20 matching names
- ComponentColoring.v — 0/13 matching names
- ConcreteState.v — 6/6 matching names
- ConcreteStatePreservation.v — 1/1 matching names
- ExecutionConfinement.v — 0/11 matching names
- ForwardCapabilityHistory.v — 0/37 matching names
- Helpers.v — 32/32 matching names
- LibTactics.v — 0/25 matching names
- LiveCapabilityStack.v — 0/49 matching names
- MutableCapability.v — 0/19 matching names
- PotentialCapability.v — 0/1 matching names
- PotentialCapabilityAtomic.v — 0/47 matching names
- PotentialCapabilityCore.v — 0/31 matching names
- PotentialCapabilityPrivate.v — 0/23 matching names
- PotentialCapabilityRDMPop.v — 0/37 matching names
- PotentialCapabilityResume.v — 0/1 matching names
- Preservation.v — 6/6 matching names
- Properties.v — 32/57 matching names
- ProtectedFieldPreservation.v — 0/4 matching names
- ProtectionHistory.v — 0/27 matching names
- Reachability.v — 3/16 matching names
- ReadonlyHelper.v — 6/6 matching names
- ReadonlyNoMutation.v — 1/1 matching names
- ReadonlyStatePreservation.v — 7/7 matching names
- Subtyping.v — 7/6 matching names
- Tactics.v — 0/1 matching names
- TransitiveStatePreservation.v — 3/3 matching names
- Typing.v — 49/49 matching names
- ViewpointAdaptation.v — 7/1 matching names
- WFNOMutationEXP.v — 2/2 matching names
- WatchedFrames.v — 0/4 matching names
