module Helpers where

open import Syntax
open import Subtyping using (get; InDom; first; next)
open import Agda.Builtin.Bool

private
  variable
    X Y : Set
    xs : List X
    i j : Nat

length : List X → Nat
length [] = zero
length (_ ∷ xs) = suc (length xs)

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

_≢_ : X → X → Set
x ≢ y = x ≡ y → Empty

lift : ∀ (f : X → Y) {x y} → x ≡ y → f x ≡ f y
lift f refl = refl

snoc : List X → X → List X
snoc [] v = v ∷ []
snoc (x ∷ xs) v = x ∷ snoc xs v

mapM : (X → Maybe Y) → List X → Maybe (List Y)
mapM f [] = just []
mapM f (x ∷ xs) with f x | mapM f xs
... | just y | just ys = just (y ∷ ys)
... | _ | _ = nothing

mapLength : (f : X → Maybe Y) (xs : List X) {ys : List Y} →
  mapM f xs ≡ just ys → length ys ≡ length xs
mapLength f [] refl = refl
mapLength f (x ∷ xs) h with f x | mapM f xs in eq
... | just y | just ys with h
...   | refl = lift suc (mapLength f xs eq)
mapLength f (x ∷ xs) () | nothing | _
mapLength f (x ∷ xs) () | just _ | nothing

static-getType-list : SEnv → List Var → Maybe SEnv
static-getType-list s = mapM (get s)

static-getType-list-preserves-length : (s : SEnv) (args : List Var) {ts : SEnv} →
  static-getType-list s args ≡ just ts → length ts ≡ length args
static-getType-list-preserves-length s = mapLength (get s)

runtime-lookup-list : REnv → List Var → Maybe (List Value)
runtime-lookup-list r = mapM (get (REnv.vars r))

forallb2 : (X → Y → Bool) → List X → List Y → Bool
forallb2 f [] [] = true
forallb2 f (x ∷ xs) (y ∷ ys) with f x y
... | true = forallb2 f xs ys
... | false = false
forallb2 f _ _ = false

update : Nat → X → List X → List X
update _ v [] = []
update zero v (_ ∷ xs) = v ∷ xs
update (suc i) v (x ∷ xs) = x ∷ update i v xs

update-r-env-value : REnv → Var → Value → REnv
update-r-env-value (env vs) x v = env (update x v vs)

update-same : (v : X) → InDom xs i → get (update i v xs) i ≡ just v
update-same _ first = refl
update-same v (next h) = update-same v h

update-diff : (xs : List X) (i j : Nat) (v : X) → i ≢ j → get (update i v xs) j ≡ get xs j
update-diff [] _ _ _ _ = refl
update-diff (_ ∷ xs) zero zero v ne with ne refl
... | ()
update-diff (_ ∷ xs) zero (suc j) _ _ = refl
update-diff (_ ∷ xs) (suc i) zero _ _ = refl
update-diff (_ ∷ xs) (suc i) (suc j) v ne = update-diff xs i j v (λ e → ne (lift suc e))

update-length : (i : Nat) (v : X) (xs : List X) → length (update i v xs) ≡ length xs
update-length _ _ [] = refl
update-length zero _ (_ ∷ _) = refl
update-length (suc i) v (_ ∷ xs) = lift suc (update-length i v xs)

gget-dom : (xs : List X) (i : Nat) {v : X} → get xs i ≡ just v → InDom xs i
gget-dom (_ ∷ _) zero refl = first
gget-dom (_ ∷ xs) (suc i) h = next (gget-dom xs i h)

gget-not-dom : (xs : List X) (i : Nat) → get xs i ≡ nothing → length xs ≤ i
gget-not-dom [] _ _ = z≤n
gget-not-dom (_ ∷ xs) (suc i) h = s≤s (gget-not-dom xs i h)

gget-Some : {xs : List X} → InDom xs i → Σ X (λ v → get xs i ≡ just v)
gget-Some (first {x}) = x , refl
gget-Some (next h) = gget-Some h

nth-error-Some-exists : {xs : List X} → InDom xs i → Σ X (λ v → get xs i ≡ just v)
nth-error-Some-exists = gget-Some

last : (xs : List X) (v : X) → get (snoc xs v) (length xs) ≡ just v
last [] _ = refl
last (_ ∷ xs) v = last xs v

old : (v : X) → InDom xs i → get (snoc xs v) i ≡ get xs i
old _ first = refl
old v (next h) = old v h

runtime-getObj-update-same : {h : Heap} (v : Obj) → InDom h i → get (update i v h) i ≡ just v
runtime-getObj-update-same = update-same

runtime-getObj-update-diff : (h : Heap) (i j : Loc) (v : Obj) → i ≢ j → get (update i v h) j ≡ get h j
runtime-getObj-update-diff = update-diff

runtime-getVal-update-same : (r : REnv) (v : Value) → InDom (REnv.vars r) i →
  get (REnv.vars (update-r-env-value r i v)) i ≡ just v
runtime-getVal-update-same (env vs) v = update-same v

runtime-getVal-update-diff : (r : REnv) (i j : Var) (v : Value) → i ≢ j →
  get (REnv.vars (update-r-env-value r i v)) j ≡ get (REnv.vars r) j
runtime-getVal-update-diff (env vs) = update-diff vs

runtime-getObj-dom : (r : Heap) (i : Nat) {v : Obj} → get r i ≡ just v → InDom r i
runtime-getObj-dom r = gget-dom r

runtime-getObj-not-dom : (r : Heap) (i : Nat) → get r i ≡ nothing → length r ≤ i
runtime-getObj-not-dom r = gget-not-dom r

getVal-dom : (r : List Value) (i : Nat) {v : Value} → get r i ≡ just v → InDom r i
getVal-dom r = gget-dom r

getVal-not-dom : (r : List Value) (i : Nat) → get r i ≡ nothing → length r ≤ i
getVal-not-dom r = gget-not-dom r

runtime-getVal-dom : (r : REnv) (i : Nat) {v : Value} → get (REnv.vars r) i ≡ just v → InDom (REnv.vars r) i
runtime-getVal-dom r = gget-dom (REnv.vars r)

runtime-getVal-not-dom : (r : REnv) (i : Nat) → get (REnv.vars r) i ≡ nothing → length (REnv.vars r) ≤ i
runtime-getVal-not-dom r = gget-not-dom (REnv.vars r)

static-getType-dom : (r : SEnv) (i : Nat) {v : Ty} → get r i ≡ just v → InDom r i
static-getType-dom r = gget-dom r

static-getType-not-dom : (r : SEnv) (i : Nat) → get r i ≡ nothing → length r ≤ i
static-getType-not-dom r = gget-not-dom r

find-class-dom : (r : CT) (i : Nat) {v : Class} → get r i ≡ just v → InDom r i
find-class-dom r = gget-dom r

runtime-getObj-Some : {h : Heap} → InDom h i → Σ RT (λ t → Σ (List Value) (λ vs → get h i ≡ just (obj t vs)))
runtime-getObj-Some h with gget-Some h
... | obj t vs , e = t , vs , e

runtime-getObj-last : (h : Heap) (t : RT) (vs : List Value) →
  get (snoc h (obj t vs)) (length h) ≡ just (obj t vs)
runtime-getObj-last h t vs = last h (obj t vs)

runtime-getObj-last2 : {h : Heap} (t : RT) (vs : List Value) →
  InDom h i → get (snoc h (obj t vs)) i ≡ get h i
runtime-getObj-last2 t vs = old (obj t vs)

static-getType-last : (s : SEnv) (t : Ty) → get (snoc s t) (length s) ≡ just t
static-getType-last = last

runtime-getVal-last : (r : REnv) (v : Value) → get (snoc (REnv.vars r) v) (length (REnv.vars r)) ≡ just v
runtime-getVal-last r = last (REnv.vars r)

runtime-getVal-last2 : (r : REnv) (v : Value) → InDom (REnv.vars r) i →
  get (snoc (REnv.vars r) v) i ≡ get (REnv.vars r) i
runtime-getVal-last2 r v = old v

find-class-Some : {ct : CT} → InDom ct i → Σ Class (λ d → get ct i ≡ just d)
find-class-Some = gget-Some

bound : CT → ClassName → Maybe QC
bound ct c with get ct c
... | nothing = nothing
... | just d = just (ClassSig.bound (Class.sig d))

data All {X : Set} (P : X → Set) : List X → Set where
  nil : All P []
  cons : ∀ {x xs} → P x → All P xs → All P (x ∷ xs)

Forall-nth-error : {P : X → Set} {xs : List X} {x : X} (i : Nat) →
  All P xs → get xs i ≡ just x → P x
Forall-nth-error zero (cons h _) refl = h
Forall-nth-error (suc i) (cons _ hs) e = Forall-nth-error i hs e

Forall-update : {P : X → Set} {xs : List X} {v : X} →
  All P xs → P v → InDom xs i → All P (update i v xs)
Forall-update (cons _ hs) h first = cons h hs
Forall-update (cons p hs) h (next d) = cons p (Forall-update hs h d)

data All₂ {X Y : Set} (P : X → Y → Set) : List X → List Y → Set where
  nil : All₂ P [] []
  cons : ∀ {x y xs ys} → P x y → All₂ P xs ys → All₂ P (x ∷ xs) (y ∷ ys)

Forall2-nth-error : {P : X → Y → Set} {xs : List X} {ys : List Y} {x : X} {y : Y} (i : Nat) →
  All₂ P xs ys → get xs i ≡ just x → get ys i ≡ just y → P x y
Forall2-nth-error zero (cons h _) refl refl = h
Forall2-nth-error (suc i) (cons _ hs) e f = Forall2-nth-error i hs e f

Forall2-update : {P : X → Y → Set} {xs : List X} {ys : List Y} {v : X} →
  All₂ P xs ys → InDom ys i → (∀ y → get ys i ≡ just y → P v y) → All₂ P (update i v xs) ys
Forall2-update (cons _ hs) first h = cons (h _ refl) hs
Forall2-update (cons p hs) (next d) h = cons p (Forall2-update hs d h)
