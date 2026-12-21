module Runtime where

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
    s : SEnv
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

this : List Value → Maybe Loc
this (ref i ∷ _) = just i
this _ = nothing

get-this-var-mapping-app-null-last : (vs : List Value) → this (snoc vs nullV) ≡ this vs
get-this-var-mapping-app-null-last [] = refl
get-this-var-mapping-app-null-last (nullV ∷ _) = refl
get-this-var-mapping-app-null-last (ref _ ∷ _) = refl

get-this-var-mapping-update-vars-app-null : (r : REnv) →
  this (vars (setVars r (snoc (vars r) nullV))) ≡ this (vars r)
get-this-var-mapping-update-vars-app-null r = get-this-var-mapping-app-null-last (vars r)

get-this-var-mapping-runtime-getVal : this (vars r) ≡ just i → get (vars r) 0 ≡ just (ref i)
get-this-var-mapping-runtime-getVal {r = env (ref _ ∷ _)} refl = refl

get-this-qualified-type-nth-error : get s 0 ≡ just a → get s 0 ≡ just a
get-this-qualified-type-nth-error e = e

vpa-mutability-tt-sctype-abstract-state : ∀ x y → cls (vpa-mutability-tt-abstract-state x y) ≡ cls y
vpa-mutability-tt-sctype-abstract-state x y = refl

vpa-mutability-tt-sctype-readonly-state : ∀ x y → cls (vpa-mutability-tt-readonly-state x y) ≡ cls y
vpa-mutability-tt-sctype-readonly-state x y = refl

project : ∀ {X : Set} → (RT → X) → Heap → Loc → Maybe X
project g h i with get h i
... | just o = just (g (typeOf o))
... | nothing = nothing

mutType : Heap → Loc → Maybe QR
mutType = project RT.qual
baseType : Heap → Loc → Maybe ClassName
baseType = project RT.cls
runtimeType : Heap → Loc → Maybe RT
runtimeType = project (λ x → x)

updateField : Heap → Loc → Var → Value → Heap
updateField h i f v with get h i
... | nothing = h
... | just o = update i (obj (typeOf o) (update f v (slots o))) h

update-field-length : ∀ h i f v → length (updateField h i f v) ≡ length h
update-field-length h i f v with get h i
... | nothing = refl
... | just o = update-length i (obj (typeOf o) (update f v (slots o))) h

data Agrees : QR → QC → Set where
  dynamic : ∀ {q} → Agrees q rdmC
  fixedM : Agrees mutR mutC
  fixedI : Agrees immR immC

data Fits : QR → Q → Set where
  mutableV : Fits mutR mut
  immutableV : Fits immR imm
  readonlyV : ∀ {q} → Fits q ro
  lostV : ∀ {q} → Fits q lost

Context : QR → Q → QR → Set
Context q p k = Fits q (vpa-mutability-runtime k p)

data HeapFits : QR → Q → Set where
  hm : HeapFits mutR mut
  hi : HeapFits immR imm
  hr : ∀ {q} → HeapFits q ro

Slot : CT → Heap → QR → Value → Field → Set
Slot t h k nullV d = ⊤
Slot t h k (ref i) (fld (ft _ u c) _) = Σ Obj λ o → (get h i ≡ just o) ×
  Base t (RT.cls (typeOf o)) c × HeapFits (RT.qual (typeOf o)) (vpa-mutability-rec-fld k u)

ObjectOK : CT → Heap → Obj → Set
ObjectOK t h (obj (rt q c) vs) = (Σ QC λ b → (bound t c ≡ just b) × InDom t c × Agrees q b) ×
  (Σ (List Field) λ fs → CollectFields t c fs × (length vs ≡ length fs) × All₂ (Slot t h q) vs fs)

WFHeap : CT → Heap → Set
WFHeap t h = ∀ {i o} → get h i ≡ just o → ObjectOK t h o

Live : Heap → Value → Set
Live h nullV = ⊤
Live h (ref i) = InDom h i

WFREnv : REnv → Heap → Set
WFREnv r h = InDom (vars r) 0 × (Σ Loc λ i → (this (vars r) ≡ just i) × InDom h i) × All (Live h) (vars r)

At : CT → Heap → Loc → Ty → QR → Set
At t h i a k = Σ Obj λ o → (get h i ≡ just o) × Base t (RT.cls (typeOf o)) (cls a) × Context (RT.qual (typeOf o)) (qual a) k

Typed : CT → Heap → QR → Value → Ty → Set
Typed t h k nullV a = ⊤
Typed t h k (ref i) a = At t h i a k

record Config (t : CT) (s : SEnv) (r : REnv) (h : Heap) : Set where
  constructor config
  field
    tableOK : WFTable t
    heapOK : WFHeap t h
    envOK : WFREnv r h
    staticOK : WFEnv t s
    sizes : length s ≡ length (vars r)
    typed : ∀ {i k} → this (vars r) ≡ just i → mutType h i ≡ just k →
      ∀ {x a} → get s x ≡ just a → Σ Value λ v → (get (vars r) x ≡ just v) × Typed t h k v a

widen : ∀ {p u} → p ⊑ u → Context q p k → Context q u k
widen (same _) h = h
widen {k = mutR} read _ = readonlyV
widen {k = immR} read _ = readonlyV
widen {k = mutR} bottom ()
widen {k = immR} bottom ()

qualifier-typable-subtype : Qualified t a b → Context q (qual a) k → Context q (qual b) k
qualifier-typable-subtype {k = k} h = widen {k = k} (qualified_type_subtype_q_subtype h)

wf-r-typable-subtype : WFHeap t h → At t h i a k → Qualified t a b → At t h i b k
wf-r-typable-subtype {k = k} _ (o , g , r , u) p = o , g ,
  chain r (qualified_type_subtype_base_subtype p) , qualifier-typable-subtype {k = k} p u

Forall2-nth-error-prop : ∀ {X Y : Set} (P : X → Y → Set) (xs : List X) (ys : List Y) (i : Nat) {x y} →
  All₂ P xs ys → get xs i ≡ just x → get ys i ≡ just y → P x y
Forall2-nth-error-prop P xs ys i = Forall2-nth-error i

Forall2-length : ∀ {X Y : Set} {P : X → Y → Set} {xs ys} → All₂ P xs ys → length xs ≡ length ys
Forall2-length nil = refl
Forall2-length (cons _ ps) = lift suc (Forall2-length ps)

nth-error-update-neq : ∀ {X : Set} (xs : List X) i j v → i ≢ j → get (update i v xs) j ≡ get xs j
nth-error-update-neq = update-diff

runtime-lookup-list-preserves-length : ∀ r xs → runtime-lookup-list r xs ≡ just vs → length vs ≡ length xs
runtime-lookup-list-preserves-length r xs e = mapLength (get (vars r)) xs e

heap-extension-preserves-objects : ∀ {h : Heap} (o : Obj) → InDom h i → get (snoc h o) i ≡ get h i
heap-extension-preserves-objects = old

unmap : ∀ {X Y : Set} (g : X → Maybe Y) (x : X) (xs : List X) {ys} →
  mapM g (x ∷ xs) ≡ just ys →
  Σ Y λ y → Σ (List Y) λ zs → (g x ≡ just y) × (mapM g xs ≡ just zs) × (ys ≡ y ∷ zs)
unmap g x xs e with g x | mapM g xs
... | just y | just zs = y , zs , refl , refl , unique e refl
... | nothing | _ = elim (clash refl e)
... | just _ | nothing = elim (clash refl e)

runtime-lookup-list-preserves-typing : ∀ {as} → this (vars r) ≡ just i → mutType h i ≡ just k →
  Config t s r h → static-getType-list s xs ≡ just as → runtime-lookup-list r xs ≡ just vs →
  All₂ (Typed t h k) vs as
runtime-lookup-list-preserves-typing {xs = []} g m w refl refl = nil
runtime-lookup-list-preserves-typing {r = r} {s = s} {xs = x ∷ xs} g m w e f
  with unmap (get s) x xs e | unmap (get (vars r)) x xs f
... | a , as , p , ps , refl | v , vs , q , qs , refl with Config.typed w g m {x} p
...   | u , h , tv rewrite unique h q =
  cons tv (runtime-lookup-list-preserves-typing {xs = xs} g m w ps qs)

runtime-lookup-list-preserves-wf-values : WFREnv r h → runtime-lookup-list r xs ≡ just vs → All (Live h) vs
runtime-lookup-list-preserves-wf-values {xs = []} w refl = nil
runtime-lookup-list-preserves-wf-values {r = r} {xs = x ∷ xs} w e with unmap (get (vars r)) x xs e
... | v , vs , g , p , refl = cons (Forall-nth-error x (snd (snd w)) g)
  (runtime-lookup-list-preserves-wf-values {r = r} {xs = xs} w p)
