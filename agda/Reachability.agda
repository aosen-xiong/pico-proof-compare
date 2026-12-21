module Reachability where

open import Syntax
open import Helpers
open import Subtyping
open import Lookup
open import Typing
open import Refinement using (trans; sym)
open import Bigstep using (ref-unique; no-ref)
open Obj renaming (fields to slots)

private
  variable
    h : Heap
    i j k n : Nat
    ns ms : List Nat
    X : Set
    x : X

Edge : Heap → Loc → Loc → Set
Edge h i j = Σ Obj λ o → Σ Nat λ f → (get h i ≡ just o) × (get (slots o) f ≡ just (ref j)) × InDom h j

data Reach (h : Heap) : Loc → Loc → Set where
  stay : InDom h i → Reach h i i
  hop : Edge h i j → Reach h i j
  join : Reach h i j → Reach h j k → Reach h i k

FromEnv : Heap → REnv → Loc → Set
FromEnv h r j = Σ Nat λ x → Σ Loc λ i → (get (REnv.vars r) x ≡ just (ref i)) × Reach h i j

data Absolute (t : CT) (h : Heap) : Loc → Loc → Set where
  stayA : InDom h i → Absolute t h i i
  hopA : ∀ {q c vs f} → InDom h j → get h i ≡ just (obj (rt q c) vs) → get vs f ≡ just (ref j) →
    Mutability t c f rdmF ⊎ Mutability t c f immF → Assignability t c f rda ⊎ Assignability t c f final →
    Absolute t h i j
  joinA : Absolute t h i j → Absolute t h j k → Absolute t h i k

heap-edge-reachable : Edge h i j → Reach h i j
heap-edge-reachable = hop

heap-edge-target-dom : Edge h i j → InDom h j
heap-edge-target-dom (_ , _ , _ , _ , d) = d

reachable-source-dom : Reach h i j → InDom h i
reachable-source-dom (stay d) = d
reachable-source-dom {h} {i} (hop (_ , _ , e , _)) = gget-dom h i e
reachable-source-dom (join r s) = reachable-source-dom r

data Path (h : Heap) : Loc → Loc → List Loc → Set where
  end : Path h i i []
  link : Edge h i j → Path h j k ns → Path h i k (j ∷ ns)

edge-path-app : Path h i j ns → Path h j k ms → Path h i k (ns ++ ms)
edge-path-app end q = q
edge-path-app (link e p) q = link e (edge-path-app p q)

edge-path-tail : Path h i k (j ∷ ns) → Path h j k ns
edge-path-tail (link _ p) = p

reachable-edge-path : Reach h i j → Σ (List Nat) (Path h i j)
reachable-edge-path (stay d) = [] , end
reachable-edge-path (hop e) = _ , link e end
reachable-edge-path (join p q) with reachable-edge-path p | reachable-edge-path q
... | xs , r | ys , s = xs ++ ys , edge-path-app r s

edge-path-suffix : (pre : List Nat) → Path h i k ns → (i ∷ ns) ≡ (pre ++ (j ∷ ms)) → Path h j k ms
edge-path-suffix [] p refl = p
edge-path-suffix (_ ∷ []) end ()
edge-path-suffix (_ ∷ _ ∷ _) end ()
edge-path-suffix (_ ∷ pre) (link e p) eq = edge-path-suffix pre p (tail-eq eq)
  where
    tail-eq : ∀ {i j : Nat} {xs ys} → (i ∷ xs) ≡ (j ∷ ys) → xs ≡ ys
    tail-eq refl = refl

Simple : Heap → Nat → Nat → Set
Simple h i k = Σ (List Nat) λ ns → Path h i k ns × Distinct (i ∷ ns)

cut : (i : Nat) → Path h j k ns → Distinct (j ∷ ns) → All (i ≢_) (j ∷ ns) ⊎ Simple h i k
cut {j = j} i p d with nat-eq i j
... | left refl = right (_ , p , d)
cut i end d | right ne = left (cons ne nil)
cut i (link _ p) (fresh _ d) | right ne with cut i p d
... | left a = left (cons ne a)
... | right w = right w

edge-path-simplify : Path h i k ns → Simple h i k
edge-path-simplify end = [] , end , fresh nil empty
edge-path-simplify {i = i} (link e p) with edge-path-simplify p
... | ns , r , d with cut i r d
...   | left a = _ , link e r , fresh a d
...   | right w = w

edge-path-nodes-dom : Path h i j ns → InDom h i → All (InDom h) (i ∷ ns)
edge-path-nodes-dom end d = cons d nil
edge-path-nodes-dom (link e p) d = cons d (edge-path-nodes-dom p (heap-edge-target-dom e))

-- Count by removing one occupied index from the finite list of candidates.
range : Nat → List Nat
range zero = []
range (suc n) = 0 ∷ map suc (range n)

map-length : (xs : List Nat) → length (map suc xs) ≡ length xs
map-length [] = refl
map-length (_ ∷ xs) = lift suc (map-length xs)

range-length : (n : Nat) → length (range n) ≡ n
range-length zero = refl
range-length (suc n) = lift suc (trans (map-length (range n)) (range-length n))

range-member : ∀ {xs : List X} → InDom xs i → Member i (range (length xs))
range-member first = hd
range-member (next p) = tl (raise (range-member p))
  where
    raise : ∀ {i xs} → Member i xs → Member (suc i) (map suc xs)
    raise hd = hd
    raise (tl m) = tl (raise m)

remove-one : Member i ns → Σ (List Nat) λ ys → (suc (length ys) ≡ length ns) ×
  (∀ {j} → i ≢ j → Member j ns → Member j ys)
remove-one hd = _ , refl , λ { ne hd → elim (ne refl) ; ne (tl m) → m }
remove-one {ns = x ∷ xs} (tl m) with remove-one m
... | ys , eq , keep = x ∷ ys , lift suc eq , λ { ne hd → hd ; ne (tl p) → tl (keep ne p) }

count : Distinct ns → (∀ {i} → Member i ns → Member i ms) → length ns ≤ length ms
count empty inc = z≤n
count (fresh ne d) inc with remove-one (inc hd)
... | ys , eq , keep rewrite sym eq = s≤s (count d (λ m → keep (select ne m) (inc (tl m))))

simple-edge-path-length : Path h i j ns → Distinct (i ∷ ns) → InDom h i → suc (length ns) ≤ length h
simple-edge-path-length {h} p d dom with count {ms = range (length h)} d (λ m → range-member (select (edge-path-nodes-dom p dom) m))
... | le rewrite range-length (length h) = le

Within : Heap → Nat → Loc → Loc → Set
Within h zero i j = i ≡ j
Within h (suc n) i j = (i ≡ j) ⊎ (Σ Loc λ k → Edge h i k × Within h n k j)

edge-path-reachable-in : (n : Nat) → Path h i j ns → length ns ≤ n → Within h n i j
edge-path-reachable-in zero end _ = refl
edge-path-reachable-in (suc n) end _ = left refl
edge-path-reachable-in (suc n) (link e p) (s≤s d) = right (_ , e , edge-path-reachable-in n p d)

reachable-in-reachable : (n : Nat) → InDom h i → Within h n i j → Reach h i j
reachable-in-reachable zero d refl = stay d
reachable-in-reachable (suc n) d (left refl) = stay d
reachable-in-reachable (suc n) d (right (_ , e , p)) =
  join (hop e) (reachable-in-reachable n (heap-edge-target-dom e) p)

Dec : Set → Set
Dec X = X ⊎ (X → Empty)

exists-in-list-dec : (P : X → Set) → (∀ x → Dec (P x)) → (xs : List X) →
  Dec (Σ X λ x → Member x xs × P x)
exists-in-list-dec P test [] = right λ { (_ , () , _) }
exists-in-list-dec P test (x ∷ xs) with test x
... | left p = left (x , hd , p)
... | right n with exists-in-list-dec P test xs
...   | left (y , m , p) = left (y , tl m , p)
...   | right f = right λ { (_ , hd , p) → n p ; (y , tl m , p) → f (y , m , p) }

value-eq-dec : (v w : Value) → Dec (v ≡ w)
value-eq-dec nullV nullV = left refl
value-eq-dec nullV (ref _) = right λ ()
value-eq-dec (ref _) nullV = right λ ()
value-eq-dec (ref i) (ref j) with nat-eq i j
... | left refl = left refl
... | right n = right λ { refl → n refl }

dom-dec : (xs : List X) (i : Nat) → Dec (InDom xs i)
dom-dec [] _ = right λ ()
dom-dec (_ ∷ _) zero = left first
dom-dec (_ ∷ xs) (suc i) with dom-dec xs i
... | left d = left (next d)
... | right n = right λ { (next d) → n d }

slot-dec : (vs : List Value) (v : Value) → Dec (Σ Var λ i → get vs i ≡ just v)
slot-dec [] v = right λ { (_ , ()) }
slot-dec (x ∷ xs) v with value-eq-dec x v
... | left refl = left (0 , refl)
... | right ne with slot-dec xs v
...   | left (i , g) = left (suc i , g)
...   | right no = right λ { (zero , g) → ne (unique refl g) ; (suc i , g) → no (i , g) }

heap-edge-dec : (h : Heap) (i j : Loc) → Dec (Edge h i j)
heap-edge-dec h i j with get h i in e | dom-dec h j
... | nothing | _ = right λ { (_ , _ , g , _) → clash refl g }
... | just _ | right n = right λ { (_ , _ , _ , _ , d) → n d }
... | just o | left d with slot-dec (slots o) (ref j)
...   | left (f , g) = left (o , f , refl , g , d)
...   | right n = right λ { (_ , f , refl , g , _) → n (f , g) }

within-dec : (h : Heap) (n i j : Nat) → Dec (Within h n i j)
within-dec h zero i j = nat-eq i j
within-dec h (suc n) i j with nat-eq i j
... | left p = left (left p)
... | right ne with exists-in-list-dec (λ k → Edge h i k × Within h n k j) test (range (length h))
  where
    test : ∀ k → Dec (Edge h i k × Within h n k j)
    test k with heap-edge-dec h i k
    ... | right f = right λ p → f (fst p)
    ... | left e with within-dec h n k j
    ...   | left p = left (e , p)
    ...   | right f = right λ p → f (snd p)
...   | left (k , _ , r) = left (right (k , r))
...   | right f = right λ { (left p) → ne p ; (right (k , e , p)) → f (k , range-member (heap-edge-target-dom e) , e , p) }

bounded : Reach h i j → Within h (length h) i j
bounded {h} r with reachable-edge-path r
... | xs , p with edge-path-simplify p
...   | ys , s , d with simple-edge-path-length s d (reachable-source-dom r)
...     | le = edge-path-reachable-in (length h) s (drop le)
  where
    drop : ∀ {m n} → suc m ≤ n → m ≤ n
    drop {zero} _ = z≤n
    drop {suc m} (s≤s e) = s≤s (drop e)

reachable-dec : (h : Heap) (i j : Loc) → Dec (Reach h i j)
reachable-dec h i j with dom-dec h i
... | right no = right λ r → no (reachable-source-dom r)
... | left d with within-dec h (length h) i j
...   | left p = left (reachable-in-reachable (length h) d p)
...   | right no = right λ r → no (bounded r)
