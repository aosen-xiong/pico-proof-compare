module Confinement where
open import Properties

open import Reachability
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
    P : Loc → Set
    n : Loc
    p : Result

Inside : (Loc → Set) → Nat → Nat → Set
Inside P n i = P i ⊎ (n ≤ i)

Raw : Heap → Nat → Nat → Set
Raw h i j = Σ Obj λ o → Σ Var λ f → (get h i ≡ just o) × (get (slots o) f ≡ just (ref j))

Closed : (Loc → Set) → Nat → List Value → Set
Closed P n vs = ∀ {x i} → get vs x ≡ just (ref i) → Inside P n i

Sealed : (Loc → Set) → Nat → Heap → Set
Sealed P n h = ∀ {i j} → Inside P n i → Raw h i j → Inside P n j

Confined : (Loc → Set) → Nat → REnv → Heap → Set
Confined P n r h = Closed P n (vars r) × Sealed P n h

wf-config-value-dom : Config t s r h → get (vars r) x ≡ just (ref i) → InDom h i
wf-config-value-dom {x = x} w e = Forall-nth-error x (snd (snd (envOK w))) e

slot-dom : ∀ {fs} → All₂ (Slot t h k) vs fs → get vs f ≡ just (ref j) → InDom h j
slot-dom {h = h} {f = zero} {j} (cons p _) refl = gget-dom h j (fst (snd p))
slot-dom {f = suc i} (cons _ ps) g = slot-dom {f = i} ps g

wf-raw-edge-target-dom : WFHeap t h → Raw h i j → InDom h j
wf-raw-edge-target-dom {i = i} w (o , f , e , p) with w {i} e
... | _ , _ , _ , _ , all = slot-dom {f = f} all p

outside : ∀ {xs : List X} → InDom xs i → length xs ≤ i → Empty
outside first ()
outside (next d) (s≤s n) = outside d n

initial-state-is-confined : Config t s r h → Confined (FromEnv h r) (length h) r h
initial-state-is-confined {t} {s} {r} {h} w = roots , closed
  where
    roots : Closed (FromEnv h r) (length h) (vars r)
    roots {x} g = left (x , _ , g , stay (wf-config-value-dom {x = x} w g))
    closed : Sealed (FromEnv h r) (length h) h
    closed {i} (left (x , l , e , p)) raw@(o , f , g , u) =
      left (x , l , e , join p (hop (o , f , g , u , wf-raw-edge-target-dom {i = i} (heapOK w) raw)))
    closed {i} (right n) (_ , _ , e , _) = elim (outside (gget-dom h i e) n)

eval-expr-preserves-confinement : Confined P n r h → EvalExpr t r h e (ref i) ok r h → Inside P n i
eval-expr-preserves-confinement (c , _) (varE {x} g) = c {x} g
eval-expr-preserves-confinement (c , d) (readE {x} {f} g l slot) = d (c {x} g) (_ , f , l , slot)

update-origin : (xs : List X) (i j : Nat) (v : X) {u : X} → get (update i v xs) j ≡ just u →
  (get xs j ≡ just u) ⊎ ((j ≡ i) × (v ≡ u))
update-origin (x ∷ xs) zero zero v refl = right (refl , refl)
update-origin (x ∷ xs) zero (suc j) v e = left e
update-origin (x ∷ xs) (suc i) zero v e = left e
update-origin (x ∷ xs) (suc i) (suc j) v e with update-origin xs i j v e
... | left p = left p
... | right (eq , r) = right (lift suc eq , r)

raw-edge-after-update : get h x ≡ just o → Raw (updateField h x f v) i j → Raw h i j ⊎ ((i ≡ x) × (v ≡ ref j))
raw-edge-after-update {h} {x} {o} {f} {v} {i} e (u , y , g , l) rewrite e
  with update-origin h x i (obj (typeOf o) (update f v (slots o))) g
... | left p = left (u , y , p , l)
... | right (refl , refl) with update-origin (slots o) f y v l
...   | left p = left (o , y , e , p)
...   | right (_ , r) = right (refl , r)

snoc-origin : (xs : List X) (v : X) {i : Nat} {u : X} → get (snoc xs v) i ≡ just u →
  (get xs i ≡ just u) ⊎ ((i ≡ length xs) × (v ≡ u))
snoc-origin [] v {zero} refl = right (refl , refl)
snoc-origin (_ ∷ _) v {zero} g = left g
snoc-origin (_ ∷ xs) v {suc i} g with snoc-origin xs v {i} g
... | left p = left p
... | right (eq , r) = right (lift suc eq , r)

raw-edge-after-append : ∀ h o → Raw (snoc h o) i j →
  Raw h i j ⊎ ((i ≡ length h) × (Σ Var λ f → get (slots o) f ≡ just (ref j)))
raw-edge-after-append {i} h o (u , f , g , l) with snoc-origin h o {i} g
... | left p = left (u , f , p , l)
... | right (e , refl) = right (e , f , l)

env-confined-lookup-list : ∀ r xs → Closed P n (vars r) → runtime-lookup-list r xs ≡ just vs → Closed P n vs
env-confined-lookup-list r xs env′ e {x} g with runtime-lookup-list-nth-zs {r} {xs} {i = x} e g
... | j , _ , l = env′ {j} l

InsideV : (Loc → Set) → Nat → Value → Set
InsideV P n nullV = ⊤
InsideV P n (ref i) = Inside P n i

env-confined-update : ∀ r x v → Closed P n (vars r) → InsideV P n v → Closed P n (vars (update-r-env-value r x v))
env-confined-update r x v c d {y} g with update-origin (vars r) x y v g
... | left p = c {y} p
... | right (_ , refl) = d


Untouched : (Loc → Set) → Nat → Heap → Heap → Set
Untouched P n h h′ = ∀ {i o} → suc i ≤ n → (P i → Empty) → get h i ≡ just o → get h′ i ≡ just o

too-big : suc i ≤ i → Empty
too-big (s≤s l) = too-big l

apart : suc i ≤ n → (P i → Empty) → Inside P n j → j ≢ i
apart _ no (left p) refl = no p
apart le _ (right ge) refl = too-big (trans≤ le ge)

sealed-write : ∀ h i f v → get h i ≡ just o → Sealed P n h → InsideV P n v → Sealed P n (updateField h i f v)
sealed-write h i f v g s d {j} p raw with raw-edge-after-update {h} {i} {f = f} {v} {j} g raw
... | left e = s p e
... | right (_ , refl) = d

sealed-new : ∀ h a vs → Sealed P n h → Closed P n vs → Sealed P n (snoc h (obj a vs))
sealed-new h a vs s d {i} p raw with raw-edge-after-append {i} h (obj a vs) raw
... | left e = s p e
... | right (_ , f , g) = d {f} g

snoc-closed : ∀ vs → Closed P n vs → Closed P n (snoc vs nullV)
snoc-closed vs c {x} g with snoc-origin vs nullV {x} g
... | left p = c {x} p
... | right (_ , ())

cons-closed : Inside P n i → Closed P n vs → Closed P n (ref i ∷ vs)
cons-closed d _ {zero} refl = d
cons-closed _ c {suc i} g = c {i} g

returned-closed : ∀ r x u out → Return r x u out p r′ → Closed P n (vars r) → Closed P n (vars out) → Closed P n (vars r′)
returned-closed r x u out (success {nullV} _) c d = env-confined-update r x nullV c tt
returned-closed r x u out (success {ref i} g) c d = env-confined-update r x (ref i) c (d {result (body u)} g)
returned-closed r x u out (failure _) c d = d

write-confined : ∀ h i f v → ∀ {a} → get h i ≡ just o → WriteResult h i f v a p h′ →
  Inside P n i → InsideV P n v → Sealed P n h → Sealed P n h′ × Untouched P n h h′
write-confined h i f v g denied _ _ s = s , (λ _ _ e → e)
write-confined {o} {P = P} {n} h i f v g changed p d s = sealed-write h i f v g s d , keep
  where
    keep : Untouched P n h (updateField h i f v)
    keep {j} lt no e rewrite g =
      trans (update-diff h i j (obj (typeOf o) (update f v (slots o))) (apart lt no p)) e

confine : n ≤ length h → Confined P n r h → Eval t r h st p r′ h′ → Confined P n r′ h′ × Untouched P n h h′
confine le w skipS = w , (λ _ _ e → e)
confine {r = r} le (c , s) (localS _) = (snoc-closed (vars r) c , s) , (λ _ _ e → e)
confine {r = r} le w (assignS {x} {v = nullV} _ _) =
  (env-confined-update r x nullV (fst w) tt , snd w) , (λ _ _ e → e)
confine {r = r} le w (assignS {x} {v = ref i} _ ev) =
  (env-confined-update r x (ref i) (fst w) (eval-expr-preserves-confinement w ev) , snd w) , (λ _ _ e → e)
confine le w (failS _ _) = w , (λ _ _ e → e)
confine {n} {h} {P} {r} le (c , s) (writeS {x} {f} {y} {i} {v = v} g e _ _ rhs wr)
  with write-confined h i f v e wr (c {x} g) (value-in v rhs) s
  where
    value-in : ∀ v → get (vars r) y ≡ just v → InsideV P n v
    value-in nullV _ = tt
    value-in (ref j) l = c {y} l
... | s′ , keep = (c , s′) , keep
confine le w (nullWrite _) = w , (λ _ _ e → e)
confine {h = h} {r = r} le (cl , s) (newS {x} {b} {c} {xs} {vs = vs} {k} _ g _) =
  let a = rt (vpa-mutability-object-creation k b) c in
  (env-confined-update r x (ref (length h)) cl (right le) ,
    sealed-new h a vs s (env-confined-lookup-list r xs cl g)) ,
    (λ {i} _ _ e → runtime-getObj-app-left (obj a vs) (gget-dom h i e) e)
confine {r = r} le (cl , s) (callS {x} {y = y} {xs} {u = u} {vs} {out = out} g _ _ vals ev res)
  with confine le ((λ {x} → cons-closed {vs = vs} (cl {y} g) (λ {j} → env-confined-lookup-list r xs cl vals {j}) {x}) , s) ev
... | (c′ , s′) , keep = (returned-closed r x u out res cl c′ , s′) , keep
confine le w (nullCall _) = w , (λ _ _ e → e)
confine le w (seqS p q) with confine le w p
... | w′ , a with confine (trans≤ le (eval-stmt-preserves-heap-domain-simple p)) w′ q
...   | w″ , b = w″ , λ {i} d no e → b {i} d no (a {i} d no e)
confine le w (stopS p _) = confine le w p

eval-stmt-preserves-confinement : n ≤ length h → Confined P n r h → Eval t r h st p r′ h′ → Confined P n r′ h′
eval-stmt-preserves-confinement le w ev = fst (confine le w ev)

confined-eval-preserves-old-object : n ≤ length h → Confined P n r h → Eval t r h st ok r′ h′ →
  get h i ≡ just (obj (rt q c) vs) → get h′ i ≡ just (obj (rt q c) ws) → suc i ≤ n → (P i → Empty) → vs ≡ ws
confined-eval-preserves-old-object {i = i} le w ev g p d no =
  lift slots (unique (snd (confine le w ev) {i} d no g) p)

in-range : ∀ {xs : List X} → InDom xs i → suc i ≤ length xs
in-range first = s≤s z≤n
in-range (next d) = s≤s (in-range d)

eval-preserves-old-unreachable-object : Config t s r h → Eval t r h st ok r′ h′ →
  get h i ≡ just (obj (rt q c) vs) → get h′ i ≡ just (obj (rt q c) ws) → (FromEnv h r i → Empty) → vs ≡ ws
eval-preserves-old-unreachable-object {h = h} {i = i} w ev g p =
  confined-eval-preserves-old-object {i = i} (refl≤ _) (initial-state-is-confined w) ev g p (in-range (gget-dom h i g))
