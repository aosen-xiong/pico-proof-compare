module ReadonlyState where
open import LabelHeap using (guard-mut)

open import LabelProof
open import LabelCall using (nonmut)
open import Agda.Builtin.Bool
open import Labels
open import Immutable
open import Preservation
open import Reachability
open import Confinement using (snoc-origin; update-origin)
open import Properties
open import Dispatch
open import HeapChange
open import Runtime
open import Bigstep
open import Syntax
open import Subtyping
open import Helpers
open import ViewpointAdaptation
open import Lookup
open import Typing
open import Refinement using (trans; sym)
open import Agda.Builtin.Unit
open REnv
open Obj renaming (fields to slots)
open Ty
open Method
open MethodBody
private
  variable
    t : CT
    s z : SEnv
    u : Method
    d : Nat
    X Y : Set
    r r′ r″ : REnv
    h h′ h″ : Heap
    i j x y f c : Nat
    a b : Ty
    q k : QR
    o : Obj
    v w : Value
    vs ws : List Value
    xs : List Nat
    m : Scope
    e : Expr
    st st′ : Stmt

open MethodSig hiding (name)
open WFMethod
open Config
private
  variable
    n : MethodName
    l : Method
    argsT : SEnv
    target : Ty
private
  variable
    index : Var
    rootLoc : Loc
    initial : List Value
open import Refinement using (view; method-signature-refinement-parameter-rdm-or-bot; method-signature-refinement-receiver-base)
private
  variable
    P : Palette
    L M : Paint P
    p u′ : Q
    d′ : QF
    b′ : QC

Respects : (Loc → Set) → SEnv → REnv → Set
Respects region s r = ∀ {x i a} → get s x ≡ just a → get (vars r) x ≡ just (ref i) →
  region i → Nonmutable (qual a)

FromValues : Heap → List Value → Loc → Set
FromValues h vs j = Σ Loc λ i → Member (ref i) vs × Reach h i j

extract-receiver-from-wf-config : Config t s r h → Σ Loc λ i → Σ QR λ k →
  (this (vars r) ≡ just i) × InDom h i × (mutType h i ≡ just k)
extract-receiver-from-wf-config {h = h} w with context w
... | i , k , e , p = i , k , e , gget-dom h i (fst (snd (project-inv RT.qual h i p))) , p

subtype-safe-implies-safe : Qualified t a b → Nonmutable (qual a) → Nonmutable (qual b)
subtype-safe-implies-safe p h with qualified_type_subtype_q_subtype p
... | same _ = h
... | read = nro
... | bottom with h
...   | ()

reachable-dom : Reach h i j → InDom h j
reachable-dom (stay d) = d
reachable-dom (hop e) = heap-edge-target-dom e
reachable-dom (join _ p) = reachable-dom p

confinement-from-all-readonly-env : Config t s r h → (∀ {x a} → get s x ≡ just a → Nonmutable (qual a)) →
  Respects (FromEnv h r) s r
confinement-from-all-readonly-env w all {x} g _ _ = all {x} g

runtime-getObj-app-left-equal : ∀ {h : Heap} o → InDom h i → get h i ≡ get (snoc h o) i
runtime-getObj-app-left-equal o d = sym (old o d)

reachable-locations-from-initial-env-dom : FromEnv h r i → InDom h i
reachable-locations-from-initial-env-dom (_ , _ , _ , p) = reachable-dom p

callee-frame-respects-protected-set : ∀ ms → Frame t h i vs ms → SafeRoots ms →
  Respects (FromEnv h (env (ref i ∷ vs))) (frame ms) (env (ref i ∷ vs))
callee-frame-respects-protected-set ms w roots {x} e _ _ = nonmut {f = x} {ms = ms} roots e

member-index : ∀ {xs : List X} {v} → Member v xs → Σ Nat λ i → get xs i ≡ just v
member-index hd = 0 , refl
member-index (tl h) with member-index h
... | i , p = suc i , p

reachable-locations-subset-reachable-from-method-frame : FromValues h (ref i ∷ vs) j → FromEnv h (env (ref i ∷ vs)) j
reachable-locations-subset-reachable-from-method-frame (k , m , p) with member-index m
... | x , e = x , k , e , p

initialPalette : Palette
initialPalette = palette Bool false true false (λ x y → x ≡ true → y ≡ true)
  (λ x e → e) (λ x ()) (λ _ → refl) (λ p → p refl)

blank : Paint initialPalette
blank = paint (λ _ → false)

blank-graph : Graph blank t h
blank-graph = graph (λ _ → refl) (λ {i o f d} _ _ _ → init (FieldType.mutability (Field.kind d)))
  where
    init : ∀ d → Arc initialPalette false false d
    init mutF e = e
    init roF = tt
    init immF = refl
    init rdmF = refl

blank-env : Config t s r h → Respects (FromEnv h r) s r → Vars blank s r
blank-env w conf {x} g v = tag (conf {x} g v (x , _ , v , stay (Confinement.wf-config-value-dom {x = x} w v)))
  where
    tag : ∀ {q} → Nonmutable q → Tag initialPalette q false
    tag nro = tt
    tag nimm = refl
    tag nrdm = refl
    tag nlost = tt

protected-slot : Respects (FromEnv h r) s r → Config t s r h → StmtType t s m st z → Readonly m →
  Eval t r h st ok r′ h′ → get h i ≡ just (obj (rt q c) vs) → Guard t c f m → Unchanged h′ i (rt q c) vs f
protected-slot {i = i} {f = f} conf w typ safe ev e prot =
  guards (preserve-labels ev blank w blank-graph (blank-env w conf) (λ _ _ → refl) safe typ)
    {i} {f = f} (λ ()) e prot

readonly-state-statement-preservation : Respects (FromEnv h r) s r → Config t s r h → StmtType t s m st z →
  Readonly m → Eval t r h st ok r′ h′ → FromEnv h r i → get h i ≡ just (obj (rt q c) vs) →
  get h′ i ≡ just (obj (rt q c) ws) → Protected t c f → get vs f ≡ get ws f
readonly-state-statement-preservation {h′ = h′} {i} {vs = vs} {f = f} conf w typ safe ev _ g e prot =
  end-eq {h′} {i} {vs} {f} (protected-slot {i = i} {f = f} conf w typ safe ev g (left prot)) e

transitive-state-statement-preservation : Respects (FromEnv h r) s r → Config t s r h → StmtType t s transitiveS st z →
  Eval t r h st ok r′ h′ → FromEnv h r i → get h i ≡ just (obj (rt q c) vs) →
  get h′ i ≡ just (obj (rt q c) ws) → get vs f ≡ get ws f
transitive-state-statement-preservation {h′ = h′} {i} {vs = vs} {f = f} conf w typ ev _ g e =
  end-eq {h′} {i} {vs} {f} (protected-slot {i = i} {f = f} conf w typ ts ev g (right ts)) e

successful-typed-safe-call-body : get s y ≡ just a → Find t (cls a) n l → Config t s r h →
  StmtType t s m (call x n y xs) z → Eval t r h (call x n y xs) ok r′ h′ →
  get (vars r) y ≡ just (ref i) → runtime-lookup-list r xs ≡ just vs → Readonly m →
  Σ Method λ u → Σ SEnv λ out → Σ REnv λ endR →
  Refines t (sig u) (sig l) × Body t u out × Frame t h i vs (sig u) ×
  Eval t (env (ref i ∷ vs)) h (code (body u)) ok endR h′ × SafeRoots (sig u) ×
  Readonly (scope (sig u)) × ScopeSub (scope (sig u)) m
successful-typed-safe-call-body {y = y} {i = i} gy find w typ
  (callS {u = u} g b lookup vals ev _) val args safe rewrite ref-unique g val | unique vals args
  with typed-call-has-wf-callee-frame w typ val b lookup args
... | out , body′ , cfg =
  let sub = dynamic-scope w typ val b lookup in
  u , out , _ , runtime-call-signature-refines {x = y} {i = i} w gy val b lookup find ,
  body′ , cfg , ev , typed-safe-call-runtime-no-mutable-roots w typ safe val b lookup ,
  readonly_state_submethod safe sub , sub

call-slot : get s y ≡ just a → Find t (cls a) n l → Config t s r h →
  StmtType t s m (call x n y xs) z → Eval t r h (call x n y xs) ok r′ h′ →
  get (vars r) y ≡ just (ref i) → runtime-lookup-list r xs ≡ just vs → Readonly m →
  get h j ≡ just (obj (rt q c) ws) → Guard t c f m → Unchanged h′ j (rt q c) ws f
call-slot {j = j} {f = f} gy find w typ ev val args safe e guard
  with successful-typed-safe-call-body gy find w typ ev val args safe
... | u , out , endR , rel , b , cfg , body′ , roots , safe′ , sub =
  protected-slot {i = j} {f = f} (λ {x} → callee-frame-respects-protected-set (sig u) cfg roots {x})
    cfg b safe′ body′ e (guard-sub sub guard)

readonly-field-write-preservation : st ≡ write x index y → get s x ≡ just a → qual a ≡ ro →
  Config t s r h → StmtType t s m st z → Readonly m → Eval t r h st ok r′ h′ →
  get (vars r) x ≡ just (ref i) → get h i ≡ just (obj (rt q c) vs) → Protected t c f → Unchanged h′ i (rt q c) vs f
readonly-field-write-preservation {x = x} {index} {h = h} {m} {i = i} {f = f} refl gx eq w
  (tWrite {a = a} {m = aa} _ g _ _ _ assign′ _ ok′) safe
  (writeS {i = j} {v = v} val e _ _ _ out) rx start′ guard rewrite ref-unique val rx | write-heap out =
  unchanged-write {h} {i} {i = i} {index = index} {f} {v} e start′ ne
  where
    ne : i ≡ i → index ≢ f
    ne _ refl with runtime-value-base-subtype {x = x} {i = i} w g rx (project-get {h = h} {i} RT.cls start′)
    ... | sub = impossible (trans (sym (guard-mut {m = m} {p = qual a} ok′
      (sf-assignability-subtyping sub assign′) (left guard))) (trans (lift qual (unique g gx)) eq))
      where
        impossible : mut ≡ ro → Empty
        impossible ()

readonly-field-write-preservation-with-end : st ≡ write x index y → get s x ≡ just a → qual a ≡ ro →
  Config t s r h → StmtType t s m st z → Readonly m → Eval t r h st ok r′ h′ →
  get (vars r) x ≡ just (ref i) → get h i ≡ just (obj (rt q c) vs) →
  get h′ i ≡ just (obj (rt q c) ws) → Protected t c f → get vs f ≡ get ws f
readonly-field-write-preservation-with-end {h′ = h′} {i} {vs = vs} {f = f} refl gx eq w typ safe ev rx e l guard =
  end-eq {h′} {i} {vs} {f} (readonly-field-write-preservation {i = i} {f = f} refl gx eq w typ safe ev rx e guard) l

readonly-state-preservation : st ≡ call x n y xs → get s y ≡ just a → Find t (cls a) n l →
  Config t s r h → StmtType t s m st z → Eval t r h st ok r′ h′ → Readonly m →
  get (vars r) y ≡ just (ref i) → runtime-lookup-list r xs ≡ just vs →
  FromValues h (ref i ∷ vs) j → get h j ≡ just (obj (rt q c) ws) →
  Protected t c f → Unchanged h′ j (rt q c) ws f
readonly-state-preservation {j = j} {ws = ws} {f = f} refl gy find w typ ev safe val args reach e guard =
  call-slot {j = j} {f = f} gy find w typ ev val args safe e (left guard)

readonly-state-preservation-with-end : st ≡ call x n y xs → get s y ≡ just a → Find t (cls a) n l →
  Config t s r h → StmtType t s m st z → Eval t r h st ok r′ h′ → Readonly m →
  get (vars r) y ≡ just (ref i) → runtime-lookup-list r xs ≡ just vs →
  FromValues h (ref i ∷ vs) j → get h j ≡ just (obj (rt q c) ws) →
  get h′ j ≡ just (obj (rt q c) initial) → Protected t c f → get ws f ≡ get initial f
readonly-state-preservation-with-end {h′ = h′} {j = j} {ws = ws} {f = f} refl gy find w typ ev safe val args reach e l guard =
  end-eq {h′} {j} {ws} {f} (call-slot {j = j} {f = f} gy find w typ ev val args safe e (left guard)) l

transitive-state-preservation : st ≡ call x n y xs → get s y ≡ just a → Find t (cls a) n l →
  Config t s r h → StmtType t s transitiveS st z → Eval t r h st ok r′ h′ →
  get (vars r) y ≡ just (ref i) → runtime-lookup-list r xs ≡ just vs →
  FromValues h (ref i ∷ vs) j → get h j ≡ just (obj (rt q c) ws) →
  Unchanged h′ j (rt q c) ws f
transitive-state-preservation {j = j} {ws = ws} {f = f} refl gy find w typ ev val args reach e =
  call-slot {j = j} {f = f} gy find w typ ev val args ts e (right ts)

transitive-state-preservation-with-end : st ≡ call x n y xs → get s y ≡ just a → Find t (cls a) n l →
  Config t s r h → StmtType t s transitiveS st z → Eval t r h st ok r′ h′ →
  get (vars r) y ≡ just (ref i) → runtime-lookup-list r xs ≡ just vs →
  FromValues h (ref i ∷ vs) j → get h j ≡ just (obj (rt q c) ws) →
  get h′ j ≡ just (obj (rt q c) initial) → get ws f ≡ get initial f
transitive-state-preservation-with-end {h′ = h′} {j = j} {ws = ws} {f = f} refl gy find w typ ev val args reach e l =
  end-eq {h′} {j} {ws} {f} (call-slot {j = j} {f = f} gy find w typ ev val args ts e (right ts)) l
