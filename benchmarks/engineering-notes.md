# Engineering log

## Reference and mapping

Rocq 9.1.0 compiled 39 modules with dune build in a copy of 228ea9f.
The 574 non-example names matched the compiler's .glob proof records by
module and name. The inventory includes 23 named examples separately.
Run python3 spec/inventory.py from the root to regenerate direct local
import edges and source locations. Empty mapping cells mean unaudited.
The graph includes tactics, examples and regressions outside the main port.

## Trust

Lean 4.37.0 with bundled Std only. The audit runs #print axioms on each
explicit theorem, accepting propositional extensionality, classical choice
and quotient soundness. See results.csv for each module's actual union.
No cross-prover equivalence checker is assumed. Correspondence is reviewed
against the source statements.

## Measurements

Run python3 benchmarks/check.py on macOS. One warm native lean process per
module after Lake build, with compiled dependencies. Wall time includes
startup and imports. RSS comes from wait4. Installation is excluded.
SHA-256 identifies the module text. Counts exclude empty lines and module
plumbing. Theorem statements count as specification. The line containing
the proof delimiter counts in both columns. Definitions count explicit
structures, inductives, abbreviations and defs. Auxiliary counts explicit
theorems without a reviewed mapping. No cold measurements yet.

## Foundations

Nat aliases preserve all numeric identifiers, including Var for Rocq var.
Structures replace records. List.getElem? and List.set preserve partial
lookup and non-extending updates. Forall uses membership and Forall2 is
inductive. Std list laws discharge the update obligations directly.
Qualifier embeddings qf2q and qc2q move from Typing to ViewpointAdaptation
to share the adaptation functions. Closed equations reduce by rfl.
Finite assignability cases use decide. Subtyping uses indexed induction
and inversion, retaining the Lost exception and explicit transitive rules.
The original Qualifiers.lean is a standalone pilot outside the Lake library.

## Static semantics

Directly substitute equality-bound witnesses in collection, declaration and
class rules. In particular a root contributes no fields. Factor the two
field-read, four field-write and two call rules through exhaustive functions
on method_scope. The special RO-to-RDM call premise is retained. Receiver
subtyping at an override is qualifier-only, with a separate base premise
in the refinement step. Induction plus grind handles functional lookup.
The parameter_backwards and return_forward lemmas factor out transitivity
in opposite directions, including the intermediate index bound.

## Reachability

Sets are predicates. Constructive decisions use Decidable, with field
witnesses represented by a subtype or a lifted negative proof. These
computational results count both as definitions and mapped results.
The audit includes decision functions ending in _dec. Path simplification
removes repeated starts by taking a suffix. List.Nodup.length_le_of_subset
bounds the result by the length of List.range, avoiding a finite set library.

## Big-step semantics

Represent a successful option match with an existential witness and
equality. In fieldTyped, r_type success entails that the object exists.
Use valueTyped for the null/non-null split. The context rule adds Lost
to the heap rule after runtime adaptation. Non-OK method outcomes expose
the callee environment. Sequence rules split on the first outcome and
propagate any second outcome. Substituting equality parameters reduces
the induction cases. Induction with grind and the three determinism
lemmas suffices for statement determinism. The stronger eval_preserves_objects
also covers exceptional outcomes. Field reads use inherited field lookup
and a separate finite qualifier lemma.

## Runtime properties

A shared preservesTypes relation transports values and existing objects
through writes and allocation. A pointwise characterization of configurations
uses Forall2, enabling relational composition in the callee-frame proof.
The four field-write rules share one proof. The crucial qualifier fact is
that a non-null value cannot have type Bot and therefore cannot flow into
a Lost slot. Initialization instead transports argument types through the
constructor and class bounds before establishing field typing.

## Soundness

Both call-site adaptations share static_frame. Its exceptional RO receiver
case constructs an RDM receiver in its own runtime context. For a successful
call, call_post transports the caller through heap changes, recovers the
return variable from the callee's postcondition and applies signature
refinement before updating the destination. Mutation safety uses successful
preservation only for a completed first statement. No normal-result
assumption is made for the failing call body.

## Immutable objects

Factor the protected field condition out of the shallow theorem. The
induction returns final-object existence directly. Dynamic scope subtyping
propagates strict assignability into nested calls. The AbstractState and
ConcreteState public statements share the same immutable reachability proof.

## Readonly and transitive state

The Lean proof replaces the Rocq stack and potential-history construction
with a frame-indexed invariant in FrameColors.lean. No runtime component,
typing premise or result changes. The labels and their relation exist only
inside the proof. This is a different proof strategy and affects comparisons
of supporting lemma counts. The two Rocq results about potential histories
and arbitrary watched stacks have no direct Lean counterpart.

A palette assigns labels to immutable objects, the current receiver context
and objects available as Mut. RDM fields preserve the source label. Mut
fields follow a relation whose only successor of the mutable label is itself.
At entry to a safe call all old locations can start at the same nonmutable
label. There are no mutable roots in the dynamically selected signature.

A nested frame lifts each label a to some a and uses none as its own mutable
label. Its receiver label is the lifted actual receiver's label. On return,
Option.getD replaces none with that receiver label. The lifted relation
requires the projected edge to be allowed in the caller. This is why the
caller can recover its old heap invariant even after nested writes.
The lower_tag proof uses refinement and runtime typing for the case of a
static RDM result with an immutable or mutable dynamic result.

The slot proof protects all pre-existing locations with labels different
from the mutable label. At the outermost safe call it covers every old
location, so the public statements retain their original reachability
hypothesis even though the stronger internal argument does not need it.

## Additional checks and measurement limits

Execution confinement uses the domain lemma from FrameColors and induction
over all evaluation outcomes. The examples include a well-formed runtime
witness, both accepted and rejected overrides, allocation, NPE and mutation
exceptions. A shared constructor lemma covers all three instantiations.
The comparison script reads the AnTT table and asks both native verifiers
to prove each equation by reduction. It does not run the AnTT kernel.

The Rocq measurement script uses the native dependency graph because
_RocqProject lists files out of build order. It compiles a temporary copy
twice and records the second pass. All 20 public results were closed under
the global context. Other Rocq results have no individual assumption audit.
The Rocq trust base includes its kernel, Stdlib and the imported tactic
libraries. Rosters of axioms are audited independently in each system.

LOC is an approximation. Rocq counts nonempty source lines after comment
and import removal. Lines from Proof or Proof using through Qed or Defined
count as proof. Other commands, including Ltac outside proofs, count as
specification. Exclude LibTactics and Tactics from calculus LOC totals.
Lean decision procedures are definitions for LOC and also counted as
results. Mapped counts correspond to inventory rows with Lean names.
The auxiliary column counts the remaining named results on each side,
including system-specific public results. Use the engineering log to
interpret those differences. RSS is per verifier process. Neither single
warm observations nor cumulative LOC establish relative prover speed.

## Dafny foundations

The Dafny port uses immutable algebraic datatypes and sequences. Lookups return
an option and out-of-range updates preserve the entire sequence. Forall uses
membership and Forall2 uses equal lengths and indexwise correspondence.
Qualifier and scope subtyping are finite predicates. Base subtyping uses an
existential finite path of parent edges with both endpoints in range. Empty
paths witness reflexivity and concatenation gives transitivity, including on
cyclic tables. The direct qualified rule already contains the reflexive and
transitive cases, as witnessed by qtype_refl and qtype_trans.

Dafny 4.11.0 uses its default Boogie/Z3 backend. No proof axioms were added.
Run the complete verifier before per-file position filters. The measured
process resolves all sources and verifies one file. Peak RSS covers the
Dafny process, not concurrent solver memory. Empty lemma bodies invoke SMT
verification of their postconditions. Verification batch counts include
well-formedness checks and can differ from lemma counts. The finite table
test reads the same 212 equations as the Lean/Rocq comparison.

### Dafny static semantics

Lookup uses existential natural depths. Stability at larger depths gives
uniqueness without assuming acyclic tables. Statement typing recurses on
syntax. Environment well-formedness supplies the receiver and simplifies
the local-variable index condition. Signature refinement uses finite
chains. ChainFacts and ParamFacts each establish several projections by
induction, sharing the proof for all intermediate signatures. The method
lookup name lemma also proves list membership.

### Dafny reachability

Reachability is existence of a finite path with a valid source. A path
omits the initial location. The empty path permits any equal endpoints,
including out-of-domain addresses. Search checks the source separately.
The proof removes repeated locations and bounds the resulting path by
the cardinality of the heap domain. Executable Boolean predicates implement
the four decisions. The mapped lemmas prove their specifications, with a
total Boolean test supplied to the generic existential decision.

### Dafny big-step semantics

Expression evaluation is the graph of a partial function, including the
null-dereference outcome. Statement evaluation existentially quantifies a
finite derivation tree. Recursive calls descend into the body witness and
sequences carry the intermediate state. Leaf rules ignore unused witness
data. RunUnique proves that all witnesses give the same outcome. A failed
call propagates the callee state. RunExtends proves preservation of old
runtime types for every outcome. FieldRead uses inheritance and field
lookup uniqueness to align the runtime field with its static definition.

### Dafny runtime properties

All 57 results have a counterpart. The receiver equality corollary drops
the trailing apostrophe in its Dafny identifier. WriteOK initially exceeded
30 seconds. Separating WritePremises and Permission lets the solver handle
finite qualifier cases independently of the existential lookup witnesses.
PackFrame and UnpackFrame similarly separate sequence indexing from
refinement induction. FrameChain processes overrides from parent to child,
while ReturnChain moves in the opposite direction.

### Dafny type soundness

Sound uses one induction on the finite derivation to prove preservation
on success and exclusion of mutation exceptions. The preconditions allow
null-pointer exceptions. The call case checks the declared frame, transports
it to the dispatched method, and uses receiver stability and the old heap
types to move the returned value back to the caller.

### Dafny immutable roots

ImmPath propagates immutability over a finite abstract path. ImmSlot
inducts on successful evaluation, tracking a single field of an immutable
object. WriteSlot uses static and dynamic assignability agreement and also
works for non-mutable static receivers. Strict scopes protect all fields.

### Dafny readonly and transitive state

FrameColors uses natural numbers for Lean's nested optional labels. Label
0 covers all initial objects and every immutable object, 1 marks the current
frame's mutable allocations, and higher labels represent suspended frames.
Entry shifts positive labels up by one. On exit label 1 maps to the caller's
receiver label and suspended labels shift back. Link records constraints
on mutable fields for each suspended frame. The RoundTrip lemma proves that
this encoding preserves labels on old objects. Naming the inverse arithmetic
lemma made this proof much faster. Exit limits unfolding of recursive and
quantified definitions while using their verified lemmas.

Preserve combines label preservation with preservation of a watched slot.
SafeRoots supplies the initial environment invariant. CallSlot works for
any old object. The two public corollaries retain Rocq's initial reachability
hypothesis. No labels are added to runtime objects or evaluation rules.

### Dafny regression checks and confinement

Trace simultaneously proves closure of the reachable region extended by
fresh addresses and equality of all old objects outside that region.
It handles all outcomes, including nested exceptions. The well-formed
configuration example checks that the runtime premises are satisfiable.
The exception examples explicitly construct failing derivations without
assuming typing. The object creation examples check only statement typing
as in Rocq.

Per-module filters include the directory component because Dafny matches
path substrings. A bare Preservation.dfy also selected four state modules.
The audit now checks the sum of batch counts against the unfiltered run.
Dafny timings include resolution of the whole source set, while Lean reads
compiled imports. RSS excludes solver subprocesses. These measurements
describe different verification workflows and should not be used for a
direct ranking of proof checker speed.

Run `python3 benchmarks/coverage.py` after measuring all three systems.
It checks module hashes and mapping totals, compares the sets of reviewed
Rocq statements, and lists public gaps. Only the native audits check proofs.

### Agda foundations

Agda 2.9.0 uses only builtin types and equality with --safe. InDom is the
inductive evidence that an index is below the list length. Ordinary has
exactly the five non-Lost constructors. Qualifiers.sound and complete
relate the existing Boolean decision to the inductive judgment. Helpers
specializes get for static, runtime and heap lookups. Agda uses hyphens
for names containing keywords such as abstract. The finite test translates
the AnTT table into 212 Agda equality goals after comparing it with Rocq.

### AnTT override typing

The parameter and return proofs transport evidence in opposite directions
along adapt_agree. This lemma states that applying a compatible class bound
before runtime adaptation gives the same qualifier. Both use the existing
widen proof, now exported. The native macOS check uses --no-cache because
the pinned cache reader needs Linux /proc and ELF build IDs. The second
kernel is Linux-only. The original dual-kernel log predates Override.

Run python3 benchmarks/check-ports.py on macOS. Agda measurements use
fresh source copies with imports checked in dependency order. AnTT checks
Override including all imported dependencies. Peak RSS comes from wait4.
Counts treat standalone type declarations as definitions and split proof
equations from their signatures. The local binaries under .tools/bin are
excluded from Git. The pinned AnTT source built with stable Rust 1.97.1
in 165 seconds, excluded from proof times. The official Agda 2.9.0 macOS
arm64 archive matched its release SHA-256 digest
7865f46ce9eba13b2620405a59b2316ce38ec3b14a50a860546f45173a82d343.

### AnTT callee frames

The big-step call rule evaluates the method body in a fresh environment.
Calls.static_frame uses one proof for both viewpoint tables, selected by
a Boolean. The public lemmas specialize it to the original tables. A non-null
argument cannot have Bot, and Lost lacks reflexive subtyping. This excludes
the inaccessible entries before changing the runtime qualifier context.
The exceptional RO receiver with an RDM formal uses self-typing directly.

Frames transports the resulting configuration along signature refinement.
At each override it checks the runtime class bound and looks up the matching
parent parameter by index. The frame keeps the same values and heap.
This gives the call case of mutation safety. The sequence case still needs
successful statement preservation to type the second statement.

check-ports.py measures Override, Frames and Calls independently including
imports. Top-level abbreviations count as definitions. Local clauses inside
a proof count toward its lines. Only the native macOS kernel was run here.

### AnTT statement preservation

Preservation.preservation_pico recurses on successful big-step evaluations.
The call case uses the method body's subderivation twice, once to preserve
the callee configuration and once to transport runtime types back to the
caller. The receiver address follows by induction on typed evaluations.
The proof of well_typed_no_mutation_exp now supplies both premises of the
earlier Safety recursion. Neither result assumes a separate call stack.

Writes generalizes the output environment index before pattern matching.
Matching two identical indices directly would require axiom K in AnTT.
The Rocq instance follows by using the input environment as the output.
Allocation checks constructor arguments using the abstract call table,
then uses class-bound agreement to interpret the declared field types.
The benchmark includes each module's imports and excludes tool installation.

### AnTT abstract and concrete state

Strict.unchanged compares optional field lookups and includes the final
object witness. The proof splits writes by location and field. It transports
strict assignability to dynamic callees and uses preservation_pico in the
sequence case. Immutable.reachable_abs retains both restrictions on edges.
Only the mutability restriction is needed to propagate immutability.

### AnTT readonly and transitive preservation

The big-step derivation supplies the recursion. Each call adds an Option
layer to the proof labels. Existing objects get some of the old label.
The new top label is none. The return projection sends none to the old
receiver label. Heap edges enforce the field qualifier constraints and
labels for existing objects are stable through sequences. This gives a
stronger intermediate result for every old slot satisfying the protection
condition when the initial environment is confined. The exported call
theorems retain Rocq's reachability and method-lookup premises.

LabelReturn.post_refine transports a projected tag directly up the chain of
overrides. An immutable declaring bound forces the target label to be low.
This avoids reasoning separately about each possible dynamic return type.
The nested labels are proof witnesses. They do not change evaluation or
establish Rocq's separate results quantified over arbitrary live histories.

The macOS script now checks each AnTT module with imports and no cache.
The Lib module only reexports modules. Data, record, abbreviation and
unfoldable declarations count as definitions. Other top-level signatures
count as results. The auxiliary count includes all such signatures without
a mapped Rocq result, including private helpers.

### AnTT reachability, confinement and regressions

ReachDecision uses a constructive Warshall recurrence. At stage n the
permitted intermediate locations are strictly below n. The base case
requires an in-domain identity or a heap edge. This matters for invalid
heap locations. The split on the last pivot gives a decision procedure
without enumerating lists of paths. It recomputes subproblems and has no
memoization, so verification time says little about running it on large heaps.

Paths independently checks Rocq's list-indexed path and fuel lemmas.
When the source occurs again in a simplified tail, cutting directly to
that suffix gives a simple path. Deleting the greatest allowed index from
a duplicate-free list loses at most one element. Induction on the bound
then proves the strict heap-size bound on the number of edges.

Confinement follows the evaluation derivation, including exceptional
outcomes. Updated edges and fresh objects have separate cases. A location
outside the initial reachable region keeps its old object. Regression
checks all three constructor instantiations, five operational examples
and eight well-formedness examples. Rejecting a mutable receiver override
under an RDM bound is a proof by elimination of the impossible qualifier
subtyping judgment.

### Agda static semantics

Lookup uses an indexed collection relation. Its inheritance constructor
substitutes the class's own fields directly for Rocq's equality witness.
WFType packages the successful bound lookup with its adapted subtype and
domain proofs. Typing uses total functions on the four scopes to select
field adaptation, write permissions and call adaptation. Allowed records
the scope constraint on calls, with positive Readonly witnesses for the
two scopes left after excluding abstract and concrete. The local rule
uses snoc for singleton append. Method lookup still selects the first
matching name. Dispatch proves existence and signature refinement together.

Refinement transports a predicate of a parameter and the return through
the same chain of overrides. A child RDM parameter must come from RDM or
Bot. If both parameters are RDM then the class bound is RDM, preserving
the RDM-or-Bot return condition. This yields the parent Bot conclusion
without an extra premise. Shape carries the joint return and receiver
constraint through intermediate signatures. Concrete is the union of
three pairs whose shared Bot case may have several witnesses.

All Agda checks use --safe and builtins. A clean measurement copies modules
in dependency order to a temporary directory. Later checks can load earlier
interfaces. Pico is the aggregate import check. StaticExamples covers the
three object creations and the seven examples independent of runtime typing.

### Agda big-step evaluation

Runtime represents successful object lookups by a dependent pair containing
the object and its lookup equality. The runtime type is its projection.
WFHeap takes a successful lookup as input. The two domain conversions in
Helpers relate this formulation to quantification over valid locations.
The receiver's static type lookup is definitionally lookup at zero, and
WFREnv omits Rocq's unused class-table argument.

Bigstep factors the call conclusions into Return. On success the caller
receives the updated variable. A body exception propagates the body's final
environment and heap. WriteResult distinguishes successful writes from
mutation exceptions. A sequence has a single continuation rule for any
second outcome and a separate rule for a failed first statement. None of
these proof indices add a control stack to the operational judgment.

Adaptation splits on the declared qualifier first so fixed field types
reduce with an unknown receiver. The 212 concrete equations are rechecked
after this change. Expression preservation uses field lookup determinism
to reconcile the inherited static slot with the runtime slot.

### Agda reachability

The decision procedure follows the bounded-path proof. After cutting cycles,
each visited location consumes a distinct element of the finite range of
heap indices. Removing one element preserves membership for every other
index, so a simple path has fewer edges than heap entries. Bounded search
may revisit subproblems. Its initial domain check prevents an out-of-range
location from being reachable from itself. Five normalization tests exercise
a cycle, a two-edge path, an unreachable target, a dangling reference and
out-of-range reflexivity.

### Agda runtime properties

Properties converts the pointwise configuration condition to All₂ for
structural proofs on argument lists. Rebuilding a configuration derives
liveness directly from typing. Dispatch uses agreement of the runtime
qualifier with every ancestor bound to transport parameter and return
types through overrides. HeapChange uses a relation preserving only the
runtime types of old locations. A write may change their fields. Allocation
extends the heap and uses the constructor parameter to field relation
to show that the new object is well formed. The same argument transfer
lemma applies to all four scopes. The key premise excludes a non-null
value whose target is Lost, since only Bot can be its subtype.

### Agda type soundness

Static call frames use the caller's view of the method. The special RO
receiver with an RDM contract is handled separately. Signature refinement
then transports the frame to the runtime declaration. On successful return,
the body preserves the receiver address. The heap extension lemma restores
the suspended caller's typing before assigning the return value. This is
a structural induction on Eval, including the subderivation for the body.

The no-mutation proof uses preservation for a successful sequence prefix.
A failed call can only propagate a mutation exception from its body, so
the induction hypothesis applies with the verified callee frame. These
proofs use neither a depth bound nor an explicit operational stack.

### Agda confinement and immutable state

Confinement proves closure of the reachable region and equality of every
old object outside it in one induction covering all outcomes. Immutable
tracks a protected field or a strict method scope. A successful write
cannot hit a final or receiver-dependent slot of an immutable object.
A strict scope requires a mutable receiver. Scope subtyping preserves
that restriction through dynamic dispatch. Abstract reachability then
extends the one-object theorem to every protected location.

### Agda readonly and transitive state

Each nested method body uses a fresh label type `Maybe Label`. The proof
lifts old labels with `just` and reserves `nothing` for the callee. On
return it projects `nothing` to the receiver's label in the caller.
Receiver-dependent arguments use the backwards parameter lemmas.
The result case combines signature refinement with agreement on runtime
bounds. All these witnesses belong to the induction on big-step evaluation.

Initially every old location has label false and the active label is true.
Under initial confinement the induction protects every eligible old field.
The public theorems retain the original reachability and lookup premises.
This proof leaves the evaluation rules unchanged and does not establish
equivalence with Rocq's live histories. The two public lemmas quantified
over arbitrary admissible histories remain unmapped.

### Isabelle/HOL foundations

Isabelle2026 uses pairs for qualified and runtime types, datatypes with
selectors for declarations, and lists for environments. Single-field
wrappers for constructor definitions, constructor bodies and runtime
environments are erased. Natural-number names remain list indices.
The option-valued lookup guards HOL's total list indexing with a length
test. HOL list update, list_all and list_all2 implement Rocq update,
Forall and Forall2 (also the boolean forallb2). The concrete scope order
has the same six rule schemas as the reference. Base and qualified
subtyping use inductive rules, including explicit transitivity.

The 46 mappings count specialized instances of generic list facts.
For example getVal and runtime_getVal coincide after wrapper erasure.
The lemmas commands instantiate or rename checked facts without adding
axioms. The two extra facts generalize lookup after appending one element.
The finite comparison generates a separate theory with 212 simp proofs.
The trusted base is Isabelle/HOL and its imported Main theories.

Each measured session starts from the prebuilt HOL image and checks
the target with its transitive imports. These wall times include JVM
startup and overlap across targets. Do not sum them. RSS is the process
high-water mark returned by wait4 on macOS. Proof lines count by, using
and lemmas lines. The remaining nonblank lines count as specification.

The project-local CLI uses OpenJDK 25 and two threads. This sandbox
denies the hardware CPU query. The local Scala build sets the optional
Nitpick Kodkod startup thread default to two, with the JVM property
isabelle.threads also set to two. Naproche is excluded from startup.
The ML kernel, HOL image and proof rules are unchanged. An ordinary
installation can use the standard Isabelle command on PATH.

### Isabelle static semantics

Field collection follows Rocq even on malformed tables. Missing and root
classes yield no fields. A root contributes its methods in method collection.
Named lookup searches each method list from the front and climbs only on
failure. Determinism uses induction on one derivation and inversion on
the other, with metis restricted to equality of option constructors.

The scope predicates select field and call adaptations independently of
strict assignability. The four write rules and two call rules share one
constructor each. The scope order admits every callee for an abstract
caller, only concrete or transitive callees for a concrete caller, only
readonly or transitive callees for a readonly caller, and only transitive
callees for a transitive caller. The positional call arguments follow
Typing.v and Bigstep.v (destination, method, receiver, arguments).

A refinement path admits a single bound summarizing its qualifier
constraints. The parent-side bound wins unless it is RDM. Composition
preserves covariance of results and contravariance of parameters and
receiver qualifiers. The auxiliary relation below permits equality at
Lost because signature refinement has an unconditional reflexive case.
It never replaces qsub in a typing rule. The shared summary gives the
joint result and parameter constraints without separate path inductions.
Structured proof blocks now count in proof lines from the first proof
command through the end of the fact.

### Isabelle big-step evaluation

Runtime configurations use list_all2 on the runtime and static environments
for each receiver context. Given the explicit length equality, its indexed
characterization is exactly Rocq's pointwise correspondence. Runtime types
are pairs. Mapping the runtime type selector over a successful object lookup
also witnesses existence of that object. Runtime assignability is the static
assignability function restricted to the two runtime qualifiers.

The inductive statement relation combines the two non-OK body outcomes
using a disequality guard, and uses an outcome variable for the second
statement of a sequence. A successful call updates the caller's environment.
An exceptional body propagates the callee's environment and heap unchanged.
The determinism proof inverts the second derivation with a rule specific
to the statement constructor and uses metis for the matching cases.
The heap type lemma is proved for all outcomes before specialization to OK.
The benchmark counts explicit inversion declarations as auxiliary facts.

### Isabelle reachability

The path list omits the source. Its empty case allows any index, while
reachability at distance zero requires an allocated source. A repeated
source can be removed by taking a path suffix. Distinctness then bounds
the number of edges strictly below heap length. The executable search
enumerates indices below heap length and its equivalence proof uses the
target bound on each edge. Decision procedures are represented as Boolean
functions with correctness equations in HOL. Five code_simp proofs test
a cycle, an unreachable target, a dangling reference, an empty heap and
a two-edge path.

### Isabelle runtime properties

The frame proof transports argument typing along contravariant parameter
subtyping using list_all2_trans. A separate induction on base subtyping
establishes agreement between the concrete runtime qualifier and the bound
at each superclass. This permits return values to cross a chain of overrides.
The receiver address is invariant for successful typed statements. This
does not assert an unchanged environment on exceptional returns.

### Isabelle field updates and allocation

The relation grows preserves successful runtime type lookups, so a
single argument transports both slot and variable typing. Each write
retains the object's runtime type. The new field value is checked against
the inherited field declaration. Allocation composes two pointwise list
relations through the constructor parameters before moving the initialized
fields to the extended heap. The three exported write lemmas share one
scope-polymorphic proof.

### Isabelle soundness

The static callee frame proof is parameterized by scope. Its two instances
select abstract and readonly viewpoint adaptation. The dynamic frame uses
the lookup refinement theorem and receiver subtyping. The call postcondition
moves the caller environment to the post-heap and transports the typed
return value back to the caller's qualifier context. A single induction
on evaluation excludes MUTATIONEXP and establishes configuration typing
conditional on OK. NPE remains a possible outcome.

### Isabelle immutable objects

Induction on successful big-step evaluations carries a field index and the
initial object type. Final and RDA fields are protected in every scope.
In a strict scope, writing an assignable field requires a mutable receiver,
which runtime typing excludes for immutable objects. Composition in the
sequence case uses the intermediate field vector supplied by the first
induction hypothesis. Abstract reachability propagates immutability along
RDM and immutable fields.

The Writes theory isolates the strict-scope receiver restriction. The two
direct field-write regressions reuse the corresponding big-step rules.
The sequence examples check the intermediate state and exception outcome.

The three allocation examples specialize one proof over all constructor
qualifiers. The override examples exercise variance and the different
receiver checks for mutable and receiver-dependent class bounds.

### Isabelle execution confinement

The induction carries two sets of allowed locations, the original reachable
set and every location at or above the initial heap length. A second
induction shows that lookup outside their union is unchanged for every
outcome, including exceptional exits. Specializing to successful execution
gives the Rocq theorem. Splitting the updated-object and updated-field
equalities explicitly avoided lengthy automatic proof search.

ReadonlyFrame isolates dispatch refinement and the absence of mutable
roots in the callee. A direct readonly write can only touch an Assignable
slot. Inheritance transfers the static assignability fact to the dynamic
class before comparing the protected index.

### Isabelle frame labels

Agda extends the label type with Maybe at each call. In HOL the induction
uses one fixed type, nat. Zero denotes the new frame and Suc embeds each
caller label. Projecting zero to the receiver label and Suc to its argument
preserves heap edges. Both directions are checked for all four field
qualifiers. Labels are ghost data external to the evaluation relation.

LabelHeap uses confinement of raw edge targets to transport all old graph
facts when the fresh location gets a label. The allocation proof first
transports the argument environment, so it can reuse the same constructor
link lemma without a second traversal of the arguments.

LabelCall follows refinement by induction over the override chain. A
return adapted by an immutable class bound uses runtime agreement with
the superclass bound. A receiver-dependent formal parameter in the selected
method must originate from an RDM or bottom parameter in the static method.

LabelProof performs induction on eval_stmt with the palette and assignment
generalized. The call case applies the induction hypothesis under a fresh
palette. In the sequence case, preservation supplies a well-formed
intermediate configuration and old labels agree across both steps.

ReadonlyState instantiates the induction with identical labels for old
objects. Every initial non-null variable reaches its own location, so the
Rocq environment premise suffices. The stronger internal field guarantee
does not need the target reachability premise. The statement and call
corollaries keep it, including the versions with an explicit final object.

### F* foundations

The finite qualifier and method scope relations are Boolean predicates,
including the exception to reflexivity at Lost. Z3 discharges the concrete
cases. Class and qualified subtyping use indexed derivations in Type0.
Recursion on a derivation constructs the class witness and proves the
qualifier projection. Generic list lemmas use propositional equality and
work without decidable element equality. F* requires lowercase initial
letters for functions, so Forall and Forall2 mappings start with lowercase.
See [F* verification](../fstar/README.md) for the trust and timing model.

F* lookup uses indexed witnesses rather than a search with an arbitrary
depth limit. Nested pattern matches expose the equal class and parent
indices to Z3. This preserves the missing-class rules and does not assume
a well-formed class table in the determinism proofs.

The F* static semantics uses dependent records for well-formedness.
Method well-formedness carries an output environment and its return
derivation. Dispatch computes the declaring class and a subtype path.
The transitive case constructs the intermediate lookup before composing
the two refinement proofs.

F* refinement uses a computed qualifier bound summarizing each override
path. A separate parameter summary selects the intermediate formal by
index after proving equal list lengths. Reflexive closure admits Lost in
these summaries only. The original qualifier subtyping still excludes
Lost below itself.

The F* runtime uses indexed pairs for heap fields and the static/runtime
environment correspondence. A successful read retrieves a field witness
through inheritance and transports the slot typing to the expression view.
Expression evaluation retains explicit input and output states.

In the F* big-step relation the two non-null write rules share an indexed
constructor whose result depends on the runtime assignability. The call
constructor similarly branches on the body outcome. A null placeholder
for the unused exceptional return value is internal to the derivation.
Failures retain the callee state exactly as in Rocq. The old-object proof
generalizes to all outcomes and returns the final object as a witness.

Reachable-in is represented by a path whose length is at most the fuel.
The empty path allows equality even at zero fuel. Cycle elimination and
the finite-domain length bound justify searching up to the heap size.
The decision returns either a witness or a function refuting a witness.
Five normalization checks cover cycles, dangling references, an empty
heap and two-edge traversal.

The F* override proof transports the initial frame down a refinement
chain and transports return witnesses back up the chain. The class index
in a return witness is annotated explicitly since adapting a qualified
type preserves the class while potentially changing the qualifier.

HeapChange factors the two heap operations through a record of domain
growth and preservation of runtime types at old indices. Field writes
transport the changed slot and allocation constructs the fresh slot vector
by simultaneous recursion over constructor and argument witnesses.

F* preservation recurses on successful evaluation evidence. The sequence
case feeds its intermediate configuration directly into the second proof.
The mutation exception proof reuses preservation for the successful first
statement. Calls use the method body witness returned by dispatch and
restore the caller via heap growth.

F* carries the original field value through nested calls by induction on successful big-step derivations. The guard distinguishes immutable scope from field-specific protection.

F* run_closed returns both closure and unchanged lookups for excluded old indices. Both projections hold on exceptional exits. Successful calls rebuild caller roots, while error exits retain the callee environment.

F* uses the nested labels of the Isabelle proof. Call entry lifts old labels and reserves zero for fresh mutable allocations. Return projects zero to the receiver label and decrements old labels. The proof tracks unchanged fields for every old object outside the mutable label. Public statements retain reachability premises. This does not establish the two general Rocq history results.

F* regression proofs construct indexed typing and well-formedness witnesses. The rejected receiver override follows by contradiction from the compatibility record. The shared coverage calculation now includes F*.
