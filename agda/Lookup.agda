module Lookup where

open import Syntax
open import Helpers
open import Subtyping
open import ViewpointAdaptation

infixr 3 _×_
infixr 5 _++_
_×_ : Set → Set → Set
X × Y = Σ X (λ _ → Y)

data _⊎_ (X Y : Set) : Set where
  left : X → X ⊎ Y
  right : Y → X ⊎ Y

private
  variable
    X Y : Set
    t : CT
    c d i j : Nat
    f g : Field
    a b : A
    k l : Class
    u v : Method

_++_ : List X → List X → List X
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

map : (X → Y) → List X → List Y
map h [] = []
map h (x ∷ xs) = h x ∷ map h xs

elim : Empty → X
elim ()

unique : ∀ {x y : X} {m} → m ≡ just x → m ≡ just y → x ≡ y
unique refl refl = refl

clash : ∀ {x : X} {m} → m ≡ nothing → m ≡ just x → Empty
clash refl ()

prefix-get : ∀ {xs : List X} {x} (ys : List X) → get xs i ≡ just x → get (xs ++ ys) i ≡ just x
prefix-get {i = zero} {xs = _ ∷ _} ys p = p
prefix-get {i = suc i} {xs = _ ∷ xs} ys p = prefix-get {i = i} {xs = xs} ys p

super : Class → Maybe Nat
super x = ClassSig.parent (Class.sig x)

own : Class → List Method
own x = ClassBody.methods (Class.body x)

fields : Class → List Field
fields x = ClassBody.fields (Class.body x)

parent-view : get t c ≡ just k → parent t c ≡ just d → super k ≡ just d
parent-view {t} {c} e p rewrite e = p

data CollectFields (t : CT) (c : Nat) : List Field → Set where
  missing : get t c ≡ nothing → CollectFields t c []
  root : ∀ {k} → get t c ≡ just k → super k ≡ nothing → CollectFields t c []
  inherit : ∀ {k d fs} → get t c ≡ just k → super k ≡ just d →
    CollectFields t d fs → CollectFields t c (fs ++ fields k)

data FieldLookup (t : CT) (c i : Nat) (f : Field) : Set where
  found : ∀ {fs} → CollectFields t c fs → get fs i ≡ just f → FieldLookup t c i f

Assignability : CT → Nat → Nat → A → Set
Assignability t c i a = Σ Field λ f → FieldLookup t c i f × (FieldType.mode (Field.kind f) ≡ a)

Mutability : CT → Nat → Nat → QF → Set
Mutability t c i q = Σ Field λ f → FieldLookup t c i f × (FieldType.mutability (Field.kind f) ≡ q)

collect-fields-deterministic-rel : ∀ {xs ys} → CollectFields t c xs → CollectFields t c ys → xs ≡ ys
collect-fields-deterministic-rel (missing _) (missing _) = refl
collect-fields-deterministic-rel (missing _) (root _ _) = refl
collect-fields-deterministic-rel (root _ _) (missing _) = refl
collect-fields-deterministic-rel (root _ _) (root _ _) = refl
collect-fields-deterministic-rel (missing p) (inherit q _ _) = elim (clash p q)
collect-fields-deterministic-rel (inherit q _ _) (missing p) = elim (clash p q)
collect-fields-deterministic-rel (root p h) (inherit q s _) with unique p q
... | refl = elim (clash h s)
collect-fields-deterministic-rel (inherit p s _) (root q h) with unique p q
... | refl = elim (clash h s)
collect-fields-deterministic-rel (inherit p s r) (inherit q h w) with unique p q
... | refl with unique s h
...   | refl rewrite collect-fields-deterministic-rel r w = refl

field-lookup-deterministic-rel : FieldLookup t c i f → FieldLookup t c i g → f ≡ g
field-lookup-deterministic-rel (found r p) (found s q) rewrite collect-fields-deterministic-rel r s = unique p q

field-inheritance-preserves-type : get t c ≡ just k → super k ≡ just d → FieldLookup t d i f → FieldLookup t c i f
field-inheritance-preserves-type {k = k} {i = i} p s (found {fs} r e) =
  found (inherit p s r) (prefix-get {i = i} {xs = fs} (fields k) e)

field-inheritance-subtyping : Base t c d → FieldLookup t d i f → FieldLookup t c i f
field-inheritance-subtyping (identity _) h = h
field-inheritance-subtyping (chain p q) h = field-inheritance-subtyping p (field-inheritance-subtyping q h)
field-inheritance-subtyping {t} {c} (extends dom _ p) h with gget-Some dom
... | k , e = field-inheritance-preserves-type e (parent-view {t} {c} e p) h

sf-def-subtyping : Base t c d → FieldLookup t d i f → FieldLookup t c i f
sf-def-subtyping = field-inheritance-subtyping

sf-assignability-subtyping : Base t c d → Assignability t d i a → Assignability t c i a
sf-assignability-subtyping p (f , h , e) = f , field-inheritance-subtyping p h , e

sf-assignability-deterministic-rel : Assignability t c i a → Assignability t c i b → a ≡ b
sf-assignability-deterministic-rel (_ , h , refl) (_ , w , refl) =
  lift (λ x → FieldType.mode (Field.kind x)) (field-lookup-deterministic-rel h w)

ctorDef : CT → Nat → Maybe Ctor
ctorDef t c with get t c
... | nothing = nothing
... | just k = just (ClassBody.init (Class.body k))

ctorType : CT → Nat → Maybe CtorSig
ctorType t c with ctorDef t c
... | nothing = nothing
... | just x = just (Ctor.sig x)

constructor-def-lookup-dom : ∀ {x} → ctorDef t c ≡ just x → InDom t c
constructor-def-lookup-dom {t} {c} p with get t c in e
... | just k = gget-dom t c e
... | nothing = elim (clash refl p)

constructor-sig-lookup-implies-def : ∀ {s} → ctorType t c ≡ just s →
  Σ Ctor λ x → (ctorDef t c ≡ just x) × (Ctor.sig x ≡ s)
constructor-sig-lookup-implies-def {t} {c} p with ctorDef t c
... | nothing = elim (clash refl p)
... | just x = x , refl , unique refl p

constructor-sig-lookup-dom : ∀ {s} → ctorType t c ≡ just s → InDom t c
constructor-sig-lookup-dom {t} {c} p =
  constructor-def-lookup-dom (fst (snd (constructor-sig-lookup-implies-def {t} {c} p)))


nat-eq : (x y : Nat) → (x ≡ y) ⊎ (x ≢ y)
nat-eq zero zero = left refl
nat-eq zero (suc y) = right λ ()
nat-eq (suc x) zero = right λ ()
nat-eq (suc x) (suc y) with nat-eq x y
... | left refl = left refl
... | right n = right λ { refl → n refl }

name : Method → Nat
name x = MethodSig.name (Method.sig x)

search : List Method → Nat → Maybe Method
search [] i = nothing
search (u ∷ us) i with nat-eq (name u) i
... | left _ = just u
... | right _ = search us i

retained : List Method → List Method → List Method
retained us [] = []
retained us (v ∷ vs) with search us (name v)
... | just _ = retained us vs
... | nothing = v ∷ retained us vs

override : List Method → List Method → List Method
override vs us = us ++ retained us vs

data CollectMethods (t : CT) (c : Nat) : List Method → Set where
  absent : get t c ≡ nothing → CollectMethods t c []
  base : ∀ {k} → get t c ≡ just k → super k ≡ nothing → InDom t c → CollectMethods t c (own k)
  merge : ∀ {k d ms} → get t c ≡ just k → super k ≡ just d → InDom t c → InDom t d →
    suc d ≤ ClassSig.name (Class.sig k) → CollectMethods t d ms → CollectMethods t c (override ms (own k))

data Find (t : CT) (c i : Nat) (u : Method) : Set where
  here : ∀ {k} → get t c ≡ just k → search (own k) i ≡ just u → Find t c i u
  above : ∀ {k d} → get t c ≡ just k → search (own k) i ≡ nothing →
    super k ≡ just d → Find t d i u → Find t c i u

gget-method-name-consistent : (ms : List Method) (i : Nat) → search ms i ≡ just u → name u ≡ i
gget-method-name-consistent (v ∷ vs) i e with nat-eq (name v) i
... | left p with e
...   | refl = p
gget-method-name-consistent (v ∷ vs) i e | right _ = gget-method-name-consistent vs i e

find-method-with-name-consistent : Find t c i u → name u ≡ i
find-method-with-name-consistent {i = i} (here {k} _ p) = gget-method-name-consistent (own k) i p
find-method-with-name-consistent (above _ _ _ r) = find-method-with-name-consistent r

find-method-with-name-deterministic : Find t c i u → Find t c i v → u ≡ v
find-method-with-name-deterministic (here p e) (here q h) with unique p q
... | refl = unique e h
find-method-with-name-deterministic (above p n _ _) (here q e) with unique p q
... | refl = elim (clash n e)
find-method-with-name-deterministic (here p e) (above q n _ _) with unique p q
... | refl = elim (clash n e)
find-method-with-name-deterministic (above p _ s r) (above q _ h w) with unique p q
... | refl with unique s h
...   | refl = find-method-with-name-deterministic r w

WFType : CT → Ty → Set
WFType t (ty q c) = Σ QC λ b → (bound t c ≡ just b) × (vpa-mutability-bound q b ⊑ q) × InDom t c

WFField : CT → Field → Set
WFField t (fld (ft _ q c) _) = WFType t (ty (fieldQ q) c)

WFEnv : CT → SEnv → Set
WFEnv t s = InDom s 0 × All (WFType t) s

senv-var-domain : ∀ {s x} → WFEnv t s → get s i ≡ just x → InDom t (Ty.cls x)
senv-var-domain {i = i} (_ , w) e = snd (snd (snd (Forall-nth-error i w e)))
