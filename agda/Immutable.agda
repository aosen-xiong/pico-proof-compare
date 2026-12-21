module Immutable where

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

wf-config-variable-typable : Config t s r h → get s x ≡ just a → get (vars r) x ≡ just (ref i) →
  Σ QR λ k → At t h i a k
wf-config-variable-typable {x = x} w g p with context w
... | j , k , e , u = k , typed-local {x = x} w e u g p

strict-mut : ∀ p a → vpa-assignability-cs-ts p a ≡ assignable → p ≡ mut
strict-mut mut _ _ = refl

concrete-assignability-field-write-requires-mutable-receiver : Strict m → StmtType t s m (write x f y) z →
  Σ Ty λ a → (get s x ≡ just a) × (qual a ≡ mut)
concrete-assignability-field-write-requires-mutable-receiver cs (tWrite {a = a} {m = u} _ g _ _ _ _ _ p) =
  a , g , strict-mut (qual a) u p
concrete-assignability-field-write-requires-mutable-receiver ts (tWrite {a = a} {m = u} _ g _ _ _ _ _ p) =
  a , g , strict-mut (qual a) u p

transitive-state-field-write-requires-mutable-receiver : StmtType t s transitiveS (write x f y) z →
  Σ Ty λ a → (get s x ≡ just a) × (qual a ≡ mut)
transitive-state-field-write-requires-mutable-receiver = concrete-assignability-field-write-requires-mutable-receiver ts

concrete-assignability-write-cannot-target-immutable : Strict m → Config t s r h → StmtType t s m (write x f y) z →
  get (vars r) x ≡ just (ref i) → get h i ≡ just (obj (rt immR c) vs) → Empty
concrete-assignability-write-cannot-target-immutable {x = x} st w typ val e
  with concrete-assignability-field-write-requires-mutable-receiver st typ
... | ty .mut c , g , refl with wf-config-variable-typable {x = x} w g val
...   | k , o , l , _ , fit with unique l e | fit
...     | refl | ()

concrete-state-write-cannot-target-immutable : Config t s r h → StmtType t s concreteS (write x f y) z →
  get (vars r) x ≡ just (ref i) → get h i ≡ just (obj (rt immR c) vs) → Empty
concrete-state-write-cannot-target-immutable = concrete-assignability-write-cannot-target-immutable cs

transitive-state-write-cannot-target-immutable : Config t s r h → StmtType t s transitiveS (write x f y) z →
  get (vars r) x ≡ just (ref i) → get h i ≡ just (obj (rt immR c) vs) → Empty
transitive-state-write-cannot-target-immutable = concrete-assignability-write-cannot-target-immutable ts

scope-sub : ∀ {m n} → Allowed m n → ScopeSub n m
scope-sub {n = abstractS} absCall = self
scope-sub {n = concreteS} absCall = ca
scope-sub {n = readonlyS} absCall = ra
scope-sub {n = transitiveS} absCall = ta
scope-sub (conCall h) = h
scope-sub (roCall _ _ h) = h

dynamic-scope : Config t s r h → StmtType t s m (call x n y xs) z →
  get (vars r) y ≡ just (ref i) → baseType h i ≡ just c → Find t c n u → ScopeSub (scope (sig u)) m
dynamic-scope {y = y} {i = i} w (tCall _ _ gy _ _ find _ _ _ _ a) v b lookup
  rewrite runtime-call-scope-eq {x = y} {i = i} w gy v b lookup find = scope-sub a

Protected : CT → Nat → Nat → Set
Protected t c f = Assignability t c f final ⊎ Assignability t c f rda

Guard : CT → Nat → Nat → Scope → Set
Guard t c f m = Protected t c f ⊎ Strict m

guard-sub : ∀ {p} → ScopeSub p m → Guard t c f m → Guard t c f p
guard-sub sub (left g) = left g
guard-sub sub (right g) = right (concrete_assignability_submethod g sub)

Unchanged : Heap → Nat → RT → List Value → Var → Set
Unchanged h i u vs f = Σ (List Value) λ ws → (get h i ≡ just (obj u ws)) × (get vs f ≡ get ws f)

end-eq : ∀ {u} → Unchanged h i u vs f → get h i ≡ just (obj u ws) → get vs f ≡ get ws f
end-eq (_ , g , e) l rewrite lift slots (unique g l) = e

unchanged-write : ∀ {u} → get h j ≡ just o → get h i ≡ just (obj u vs) →
  (j ≡ i → index ≢ f) → Unchanged (updateField h j index v) i u vs f
unchanged-write {h} {j} {o} {i} {vs = vs} {index} {f} {v} g l ne rewrite g with nat-eq j i
... | right no = vs , trans (update-diff h j i (obj (typeOf o) (update index v (slots o))) no) l , refl
... | left refl with unique g l
...   | refl = update index v vs , update-same _ (gget-dom h i l) , sym (update-diff vs index f v (ne refl))

not-final : ∀ {a} → Assignability t c f a → Protected t c f → runtimeMode immR a ≡ assignable → Empty
not-final r (left g) e with sf-assignability-deterministic-rel r g
... | refl with e
...   | ()
not-final r (right g) e with sf-assignability-deterministic-rel r g
... | refl with e
...   | ()

write-mode : ∀ {a} → WriteResult h i f v a ok h′ → a ≡ assignable
write-mode changed = refl

distinct-write : ∀ {a} → Config t s r h → StmtType t s m (write x index y) z →
  get (vars r) x ≡ just (ref j) → get h j ≡ just o → Assignability t (RT.cls (typeOf o)) index a →
  runtimeMode (RT.qual (typeOf o)) a ≡ assignable → get h i ≡ just (obj (rt immR c) vs) →
  Guard t c f m → j ≡ i → index ≢ f
distinct-write w typ g l slot out e (right p) refl refl = concrete-assignability-write-cannot-target-immutable p w typ g e
distinct-write w typ g l slot out e (left p) refl refl with unique l e
... | refl = not-final slot p out

shallow-abstract-immutability : get h i ≡ just (obj (rt immR c) vs) → Config t s r h → StmtType t s m st z →
  Eval t r h st ok r′ h′ → Guard t c f m → Unchanged h′ i (rt immR c) vs f
shallow-abstract-immutability e _ _ skipS _ = _ , e , refl
shallow-abstract-immutability e _ _ (localS _) _ = _ , e , refl
shallow-abstract-immutability e _ _ (assignS _ _) _ = _ , e , refl
shallow-abstract-immutability {h} {i} {f = f} e w typ (writeS {f = index} {i = j} {v = v} g l _ slot _ out) guard
  rewrite write-heap out = unchanged-write {h} {j} {i = i} {index = index} {f} {v} l e
    (distinct-write w typ g l slot (write-mode out) e guard)
shallow-abstract-immutability {h} {i} e _ _ (newS {b = b} {c} {vs = vs} {k} _ _ _) _ =
  _ , runtime-getObj-app-left (obj (rt (vpa-mutability-object-creation k b) c) vs) (gget-dom h i e) e , refl
shallow-abstract-immutability {i = i} {f = f} e w typ (callS v b lookup vals ev _) guard
  with typed-call-has-wf-callee-frame w typ v b lookup vals
... | _ , p , cw = shallow-abstract-immutability {i = i} {f = f} e cw p ev
  (guard-sub (dynamic-scope w typ v b lookup) guard)
shallow-abstract-immutability {i = i} {f = f} e w (tSeq _ p q) (seqS a b) guard
  with shallow-abstract-immutability {i = i} {f = f} e w p a guard
... | _ , g , eq with shallow-abstract-immutability {i = i} {f = f} g (preservation-pico w p a) q b guard
...   | ws , l , eq′ = ws , l , trans eq eq′
shallow-abstract-immutability _ _ _ (stopS _ ()) _



shallow-abstract-immutability-with-end : get h i ≡ just (obj (rt immR c) vs) → Config t s r h → StmtType t s m st z →
  Eval t r h st ok r′ h′ → get h′ i ≡ just (obj (rt immR c) ws) → Guard t c f m → get vs f ≡ get ws f
shallow-abstract-immutability-with-end {i = i} {vs = vs} {h′ = h′} {f = f} e w typ ev l guard =
  end-eq {h′} {i} {vs} {f} (shallow-abstract-immutability {i = i} {f = f} e w typ ev guard) l

ImmAt : Heap → Nat → Set
ImmAt h i = Σ Nat λ c → Σ (List Value) λ vs → get h i ≡ just (obj (rt immR c) vs)

frozen-slot : ∀ {d} → Slot t h immR (ref j) d →
  (FieldType.mutability (Field.kind d) ≡ rdmF) ⊎ (FieldType.mutability (Field.kind d) ≡ immF) → ImmAt h j
frozen-slot (obj (rt q c) vs , e , _ , fit) (left refl) with fit
... | hi = c , vs , e
frozen-slot (obj (rt q c) vs , e , _ , fit) (right refl) with fit
... | hi = c , vs , e

imm-step-preserves-imm : Config t s r h → get h i ≡ just (obj (rt immR c) vs) → InDom h j →
  get vs f ≡ just (ref j) → Mutability t c f rdmF ⊎ Mutability t c f immF → ImmAt h j
imm-step-preserves-imm {t} {h = h} {i} {c} {vs} {j} {f} w e dom g mutability with heapOK w {i} e
... | _ , fs , cf , _ , ps = use mutability
  where
    use : Mutability t c f rdmF ⊎ Mutability t c f immF → ImmAt h j
    use (left (d , found coll l , p)) rewrite collect-fields-deterministic-rel coll cf =
      frozen-slot {t} {h} {j} {d} (Forall2-nth-error f ps g l) (left p)
    use (right (d , found coll l , p)) rewrite collect-fields-deterministic-rel coll cf =
      frozen-slot {t} {h} {j} {d} (Forall2-nth-error f ps g l) (right p)

reachable-abs-from-imm-points-to-imm : Config t s r h → get h i ≡ just (obj (rt immR c) vs) →
  Absolute t h i j → ImmAt h j
reachable-abs-from-imm-points-to-imm w e (stayA _) = _ , _ , e
reachable-abs-from-imm-points-to-imm {i = i} w e (hopA {f = f} dom g l mu _) with unique g e
... | refl = imm-step-preserves-imm {i = i} {f = f} w e dom l mu
reachable-abs-from-imm-points-to-imm w e (joinA p q) with reachable-abs-from-imm-points-to-imm w e p
... | _ , _ , l = reachable-abs-from-imm-points-to-imm w l q

protected-locset-all-imm : Config t s r h → get h i ≡ just (obj (rt immR c) vs) →
  Absolute t h i j → ImmAt h j
protected-locset-all-imm = reachable-abs-from-imm-points-to-imm

preserve-immutable : get h rootLoc ≡ just (obj (rt immR d) initial) → Absolute t h rootLoc i →
  Config t s r h → StmtType t s m st z → Eval t r h st ok r′ h′ →
  get h i ≡ just (obj (rt q c) vs) → Guard t c f m → Unchanged h′ i (rt q c) vs f
preserve-immutable {i = i} {f = f} root′ p w typ ev e guard with protected-locset-all-imm w root′ p
... | _ , _ , g with unique e g
...   | refl = shallow-abstract-immutability {i = i} {f = f} e w typ ev guard

abstract-state-preservation : get h rootLoc ≡ just (obj (rt immR d) initial) → Absolute t h rootLoc i →
  Config t s r h → StmtType t s m st z → Eval t r h st ok r′ h′ →
  get h i ≡ just (obj (rt q c) vs) → Protected t c f → Unchanged h′ i (rt q c) vs f
abstract-state-preservation root′ p w typ ev e g = preserve-immutable root′ p w typ ev e (left g)

abstract-state-preservation-with-end : get h rootLoc ≡ just (obj (rt immR d) initial) → Absolute t h rootLoc i →
  Config t s r h → StmtType t s m st z → Eval t r h st ok r′ h′ →
  get h i ≡ just (obj (rt q c) vs) → get h′ i ≡ just (obj (rt q c) ws) → Protected t c f → get vs f ≡ get ws f
abstract-state-preservation-with-end {i = i} {h′ = h′} {vs = vs} {f = f} root′ p w typ ev e l g =
  end-eq {h′} {i} {vs} {f} (abstract-state-preservation root′ p w typ ev e g) l

concrete-state-preservation : get h rootLoc ≡ just (obj (rt immR d) initial) → Absolute t h rootLoc i →
  Config t s r h → StmtType t s concreteS st z → Eval t r h st ok r′ h′ →
  get h i ≡ just (obj (rt q c) vs) → Unchanged h′ i (rt q c) vs f
concrete-state-preservation {f = f} root′ p w typ ev e = preserve-immutable {f = f} root′ p w typ ev e (right cs)
