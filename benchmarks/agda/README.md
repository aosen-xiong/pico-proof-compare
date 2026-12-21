# Agda proof audit

Run `make agda-audit` with Agda 2.9.0. GitHub runs this check after timing. The audit covers the Agda port of the PICO reference at revision b6d04b2.

## What the checks establish

- A fresh directory starts with only the 26 Agda sources. Checking `Pico.agda` with `--safe --double-check --ignore-interfaces --no-libraries` produced an interface for every module, including the examples. This rules out missing modules and reuse of old project interfaces as explanations for the short build. The project uses Agda builtins. Default equality rules, including K, remain available.
- [Public.agda](Public.agda) fixes the types of the 18 mapped entries from the [Rocq public manifest](../../rocq/scripts/public-theorems.txt). The contracts were copied from the reviewed Agda signatures and are checked as clients of the exported proofs. They can catch a newly required premise or a weakened conclusion. They share definitions with the port, so a change inside a definition needs separate review.
- A concrete witness starts with one mutable object, declares a readonly local and allocates an immutable object into it. The file constructs both typing and big-step evaluation derivations and applies preservation to the resulting two-object heap.
- In a temporary copy only, the audit replaces the local-declaration branch of preservation with the input configuration. Agda rejects it because the post-state environment has grown. The audit requires that specific kind of type error.
- The finite test compares 212 adaptation equations with Rocq through the AnTT table and requires each equality to reduce by reflexivity in Agda.

## Statement review

I compared the public statements with their Rocq counterparts, focusing on the following dependencies.

- [Config](../../agda/Runtime.agda) retains class-table, heap, runtime and static environment well-formedness, equal lengths and indexed value typing. Successful static lookup supplies the index bound. [Preservation](../../agda/Preservation.agda) consumes successful big-step evaluation. Mutation exclusion consumes an evaluation ending in the mutation exception and derives the empty type.
- [Call evaluation](../../agda/Bigstep.agda) evaluates the method body on the receiver and argument values. Success writes the returned value into the caller. An exceptional body propagates the callee environment. The label proofs introduce no extra runtime premise.
- [Immutable](../../agda/Immutable.agda) keeps the immutable root and abstract reachability premises. Abstract preservation requires a final or receiver-dependent assignability witness. Concrete preservation covers every field in concrete scope. Both return a post-heap object of the same runtime type with equal field lookup.
- [ReadonlyState](../../agda/ReadonlyState.agda) retains argument reachability in both public call theorems. The helper `call-slot` proves a stronger result for all pre-existing objects using [nested labels](../../agda/LabelProof.agda). This explains the unused reachability proof. Readonly scope protects selected fields and transitive scope protects every field.

## Limits

No weakened conclusion was found in the reviewed public statements. The two Rocq results about arbitrary live histories and suspended frames remain unmapped. This audit does not prove equivalence of the calculi, establish non-vacuity for every rule, or independently review all 254 mappings. It does not audit the other five ports. The timing data alone cannot explain why Agda ran faster than Lean or F*.
