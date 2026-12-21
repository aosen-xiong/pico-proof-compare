module Properties where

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

selected : WFTable t → InDom t c → Find t c i u → Σ Nat λ d → Base t c d × WFMethod t d u
selected w dom p with method-lookup-in-wellformed-inherited w dom p
... | d , _ , b , _ , _ , m = d , b , m

method-body-well-typed-by-find : WFTable t → InDom t c → Find t c i u →
  Σ SEnv (StmtType t (frame (sig u)) (scope (sig u)) (code (body u)))
method-body-well-typed-by-find w dom p = _ , codeOK (snd (snd (selected w dom p)))

wf-method-sig-types : WFMethod t c u → WFType t (recv (sig u)) × All (WFType t) (params (sig u))
wf-method-sig-types w with stmt-typing-wf-env (codeOK w)
... | _ , cons r ps = r , ps

method-sig-wf-receiver-by-find : WFTable t → InDom t c → Find t c i u → WFType t (recv (sig u))
method-sig-wf-receiver-by-find w dom p = fst (wf-method-sig-types (snd (snd (selected w dom p))))

method-sig-wf-parameters-by-find : WFTable t → InDom t c → Find t c i u → All (WFType t) (params (sig u))
method-sig-wf-parameters-by-find w dom p = snd (wf-method-sig-types (snd (snd (selected w dom p))))

ctor-wf : ∀ {l} → WFTable t → get t c ≡ just l → WFCtor t c (Ctor.sig (ClassBody.init (Class.body l)))
ctor-wf {c = c} w e with class-ok {i = c} w e
... | derived _ _ p _ _ _ rewrite WFTable.matches w {c} e = p
... | object _ _ _ _ (_ , _ , b , ps , cf) _ _ rewrite WFTable.matches w {c} e | ps =
  sym b , nil , [] , cf , refl , nil

def-eq : ∀ {l} → get t c ≡ just l → ctorDef t c ≡ just (ClassBody.init (Class.body l))
def-eq {t} {c} e rewrite e = refl

constructor-lookup-wf : ∀ {b} → WFTable t → InDom t c → ctorType t c ≡ just b → WFCtor t c b
constructor-lookup-wf {t} {c} w dom p with gget-Some dom | constructor-sig-lookup-implies-def {t} {c} p
... | l , e | h , g , refl rewrite unique g (def-eq {t} {c} e) = ctor-wf {c = c} w e

constructor-params-field-count : ∀ {v b fs} → WFTable t → InDom t c → ctorDef t c ≡ just v →
  b ≡ Ctor.sig v → CollectFields t c fs → length (CtorSig.params b) ≡ length fs
constructor-params-field-count {t} {c} w dom p refl cf with gget-Some dom
... | l , e rewrite unique p (def-eq {t} {c} e) with ctor-wf {c = c} w e
...   | _ , _ , fs , r , eq , _ = trans eq (lift length (collect-fields-deterministic-rel r cf))

refl≤ : ∀ n → n ≤ n
refl≤ zero = z≤n
refl≤ (suc n) = s≤s (refl≤ n)

trans≤ : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z
trans≤ z≤n _ = z≤n
trans≤ (s≤s p) (s≤s q) = s≤s (trans≤ p q)

longer : (xs : List X) (x : X) → length xs ≤ length (snoc xs x)
longer [] x = z≤n
longer (_ ∷ xs) x = s≤s (longer xs x)

eval-stmt-preserves-heap-domain-simple : Eval t r h st ok r′ h′ → length h ≤ length h′
eval-stmt-preserves-heap-domain-simple skipS = refl≤ _
eval-stmt-preserves-heap-domain-simple (localS _) = refl≤ _
eval-stmt-preserves-heap-domain-simple (assignS _ _) = refl≤ _
eval-stmt-preserves-heap-domain-simple {h = h} (writeS {f = f} {i = i} {v = v} _ _ _ _ _ w)
  rewrite write-heap w | update-field-length h i f v = refl≤ _
eval-stmt-preserves-heap-domain-simple {h = h} (newS {b = b} {c} {vs = vs} {k} _ _ _) =
  longer h (obj (rt (vpa-mutability-object-creation k b) c) vs)
eval-stmt-preserves-heap-domain-simple (callS _ _ _ _ e _) = eval-stmt-preserves-heap-domain-simple e
eval-stmt-preserves-heap-domain-simple (seqS a b) =
  trans≤ (eval-stmt-preserves-heap-domain-simple a) (eval-stmt-preserves-heap-domain-simple b)
eval-stmt-preserves-heap-domain-simple (stopS _ ())

runtime-getObj-app-left : ∀ {h : Heap} (v : Obj) → InDom h i → get h i ≡ just o → get (snoc h v) i ≡ just o
runtime-getObj-app-left v d = trans (old v d)

project-get : (g : RT → X) → get h i ≡ just o → project g h i ≡ just (g (typeOf o))
project-get {h = h} {i} g e rewrite e = refl

project-inv : (g : RT → X) (h : Heap) (i : Loc) {x : X} → project g h i ≡ just x →
  Σ Obj λ o → (get h i ≡ just o) × (g (typeOf o) ≡ x)
project-inv g h i p with get h i
... | nothing = elim (clash refl p)
... | just o = o , refl , unique refl p

project-stable : (g : RT → X) → Eval t r h st ok r′ h′ → InDom h i → project g h i ≡ project g h′ i
project-stable {h = h} {h′ = h′} {i} g ev dom with gget-Some dom
... | obj a vs , e with runtime-preserves-r-type-heap {i = i} e ev
...   | ws , e′ = trans (project-get {h = h} {i} g e) (sym (project-get {h = h′} {i} g e′))

eval-stmt-preserves-r-type : ∀ {u} → Eval t r h st ok r′ h′ → runtimeType h i ≡ just u → InDom h i → runtimeType h′ i ≡ just u
eval-stmt-preserves-r-type r e d = trans (sym (project-stable (λ x → x) r d)) e

eval-stmt-preserves-r-muttype : Eval t r h st ok r′ h′ → mutType h i ≡ just q → InDom h i → mutType h′ i ≡ just q
eval-stmt-preserves-r-muttype r e d = trans (sym (project-stable RT.qual r d)) e

eval-stmt-preserves-r-muttype-backwards : Eval t r h st ok r′ h′ → mutType h′ i ≡ just q → InDom h i → mutType h i ≡ just q
eval-stmt-preserves-r-muttype-backwards r e d = trans (project-stable RT.qual r d) e

r-basetype-in-dom : WFHeap t h → baseType h i ≡ just c → InDom t c
r-basetype-in-dom {h = h} {i} w p with project-inv RT.cls h i p
... | o , e , refl = fst (snd (snd (fst (w {i} e))))

sq-vpa-tt-eq-qq-abstract-state : ∀ a b → qual (vpa-mutability-tt-abstract-state a b) ≡ vpa-mutability-qq-abstract-state (qual a) (qual b)
sq-vpa-tt-eq-qq-abstract-state a b = refl

sq-vpa-tt-eq-qq-readonly-state : ∀ a b → qual (vpa-mutability-tt-readonly-state a b) ≡ vpa-mutability-qq-readonly-state (qual a) (qual b)
sq-vpa-tt-eq-qq-readonly-state a b = refl

collect-fields-consistent-through-runtime-static : ∀ {fs gs a b} → WFTable t → Base t c d →
  CollectFields t c fs → CollectFields t d gs → get fs f ≡ just a → get gs f ≡ just b → a ≡ b
collect-fields-consistent-through-runtime-static {f = f} w sub p q e g =
  field-lookup-deterministic-rel {i = f} (found p e) (field-inheritance-subtyping sub (found q g))

sf-assignability-consistent-subtype : ∀ {a b} → WFTable t → Base t c d → Assignability t c f a → Assignability t d f b → a ≡ b
sf-assignability-consistent-subtype w sub a b = sf-assignability-deterministic-rel a (sf-assignability-subtyping sub b)



correspondence-to-typable : this (vars r) ≡ just i → mutType h i ≡ just k →
  (∀ {x a} → InDom s x → get s x ≡ just a → Σ Value λ v → (get (vars r) x ≡ just v) × Typed t h k v a) →
  InDom s x → get s x ≡ just a → get (vars r) x ≡ just (ref j) → At t h j a k
correspondence-to-typable e p corr d g l with corr d g
... | v , r , tv rewrite unique r l = tv

Forall2-from-nth : ∀ {P : X → Y → Set} {xs ys} → length xs ≡ length ys →
  (∀ {i a b} → InDom xs i → get xs i ≡ just a → get ys i ≡ just b → P a b) → All₂ P xs ys
Forall2-from-nth {xs = []} {[]} _ f = nil
Forall2-from-nth {xs = _ ∷ xs} {_ ∷ ys} eq f = cons (f first refl refl)
  (Forall2-from-nth (lift pred eq) (λ d → f (next d)))
  where
    pred : Nat → Nat
    pred zero = zero
    pred (suc i) = i

get-this-var-mapping-update-nonzero : ∀ vs x v → x ≢ 0 → this (update x v vs) ≡ this vs
get-this-var-mapping-update-nonzero [] _ _ _ = refl
get-this-var-mapping-update-nonzero (_ ∷ _) zero _ n = elim (n refl)
get-this-var-mapping-update-nonzero (nullV ∷ _) (suc x) _ _ = refl
get-this-var-mapping-update-nonzero (ref _ ∷ _) (suc x) _ _ = refl

get-this-var-mapping-update-vars-nonzero : ∀ r x v → x ≢ 0 → this (vars (update-r-env-value r x v)) ≡ this (vars r)
get-this-var-mapping-update-vars-nonzero r = get-this-var-mapping-update-nonzero (vars r)

stable-this : StmtType t s m st z → Eval t r h st ok r′ h′ → this (vars r) ≡ this (vars r′)
stable-this (tSkip _) skipS = refl
stable-this {r = r} (tLocal _ _ _ _) (localS _) = sym (get-this-var-mapping-app-null-last (vars r))
stable-this {r = r} (tAssign {x} _ _ _ n _ _) (assignS {v = v} _ _) =
  sym (get-this-var-mapping-update-vars-nonzero r x v n)
stable-this (tWrite _ _ _ _ _ _ _ _) (writeS _ _ _ _ _ _) = refl
stable-this {r = r} {h = h} (tNew {x} _ _ _ _ _ n _ _ _) (newS _ _ _) =
  sym (get-this-var-mapping-update-vars-nonzero r x (ref (length h)) n)
stable-this {r = r} (tCall {x} _ _ _ _ _ _ n _ _ _ _) (callS _ _ _ _ _ (success {v} _)) =
  sym (get-this-var-mapping-update-vars-nonzero r x v n)
stable-this (tCall _ _ _ _ _ _ _ _ _ _ _) (callS _ _ _ _ _ (failure ()))
stable-this (tSeq _ a b) (seqS e f) = trans (stable-this a e) (stable-this b f)
stable-this _ (stopS _ ())

eval-stmt-preserves-receiver-addr-typed : StmtType t s m st z → Eval t r h st ok r′ h′ →
  this (vars r) ≡ just i → this (vars r′) ≡ just i
eval-stmt-preserves-receiver-addr-typed p e = trans (sym (stable-this p e))

eval-stmt-preserves-receiver-addr-typed-backwards : Config t s r h → StmtType t s m st z → Eval t r h st ok r′ h′ →
  this (vars r′) ≡ just i → this (vars r) ≡ just i
eval-stmt-preserves-receiver-addr-typed-backwards w p e = trans (stable-this p e)

eval-stmt-preserves-receiver-addr-mapping-eq : Config t s r h → StmtType t s m st z → Eval t r h st ok r′ h′ →
  this (vars r) ≡ this (vars r′)
eval-stmt-preserves-receiver-addr-mapping-eq _ = stable-this

eval-stmt-preserves-receiver-addr-eq-loc′ : Config t s r h → StmtType t s m st z → Eval t r h st ok r′ h′ →
  this (vars r) ≡ just i → this (vars r′) ≡ just j → i ≡ j
eval-stmt-preserves-receiver-addr-eq-loc′ w p e a = unique (eval-stmt-preserves-receiver-addr-typed p e a)

preservation-skip : StmtType t s m skip z → Config t s r h → Config t z r h
preservation-skip (tSkip _) w = w

get-this-exists-from-wf-r-config : Config t s r h → Σ Loc λ i → this (vars r) ≡ just i
get-this-exists-from-wf-r-config w with envOK w
... | _ , (i , e , _) , _ = i , e

receiver-mutability-exists-from-bound : InDom h i → Σ QR λ k → mutType h i ≡ just k
receiver-mutability-exists-from-bound {h} {i} d with gget-Some d
... | o , e = _ , project-get {h = h} {i} RT.qual e

receiver-mutability-exists-wf-renv : WFREnv r h → this (vars r) ≡ just i → Σ QR λ k → mutType h i ≡ just k
receiver-mutability-exists-wf-renv (_ , (_ , g , d) , _) e rewrite unique g e = receiver-mutability-exists-from-bound d

context : Config t s r h → Σ Loc λ i → Σ QR λ k → (this (vars r) ≡ just i) × (mutType h i ≡ just k)
context w with get-this-exists-from-wf-r-config w
... | i , e with receiver-mutability-exists-wf-renv (envOK w) e
...   | k , p = i , k , e , p

runtime-value-base-subtype : Config t s r h → get s x ≡ just a → get (vars r) x ≡ just (ref i) →
  baseType h i ≡ just c → Base t c (cls a)
runtime-value-base-subtype {h = h} {x} {i = i} w e p b with context w
... | _ , _ , g , l with typed-local {x = x} w g l e p
...   | o , z , sub , _ rewrite unique b (project-get {h = h} {i} RT.cls z) = sub

map-index : (g : Nat → Maybe X) (xs : List Nat) (i : Nat) {ys : List X} {y : X} →
  mapM g xs ≡ just ys → get ys i ≡ just y → Σ Nat λ j → (get xs i ≡ just j) × (g j ≡ just y)
map-index g [] i refl ()
map-index g (x ∷ xs) zero p l with unmap g x xs p
... | y , ys , e , _ , refl with l
...   | refl = x , refl , e
map-index g (x ∷ xs) (suc i) p l with unmap g x xs p
... | y , ys , e , f , refl = map-index g xs i f l

static-getType-list-nth-zs : static-getType-list s xs ≡ just z → get z i ≡ just a →
  Σ Nat λ j → (get xs i ≡ just j) × (get s j ≡ just a)
static-getType-list-nth-zs {s} {xs} {i = i} = map-index (get s) xs i

runtime-lookup-list-nth-zs : runtime-lookup-list r xs ≡ just vs → get vs i ≡ just v →
  Σ Nat λ j → (get xs i ≡ just j) × (get (vars r) j ≡ just v)
runtime-lookup-list-nth-zs {r} {xs} {i = i} = map-index (get (vars r)) xs i

static-getType-list-index-strong : static-getType-list s xs ≡ just z → get xs i ≡ just j →
  get z i ≡ just a → get s j ≡ just a
static-getType-list-index-strong {s} {xs} {i = i} g l p with map-index (get s) xs i g p
... | _ , e , f rewrite unique e l = f

runtime-call-signature-refines : ∀ {l n} → Config t s r h → get s x ≡ just a → get (vars r) x ≡ just (ref i) →
  baseType h i ≡ just c → Find t c n u → Find t (cls a) n l → Refines t (sig u) (sig l)
runtime-call-signature-refines {x = x} {i} w g p b =
  method-signature-refines-subtype (tableOK w) (runtime-value-base-subtype {x = x} {i} w g p b)

runtime-call-scope-eq : ∀ {l n} → Config t s r h → get s x ≡ just a → get (vars r) x ≡ just (ref i) →
  baseType h i ≡ just c → Find t c n u → Find t (cls a) n l → scope (sig u) ≡ scope (sig l)
runtime-call-scope-eq {x = x} {i} w g p b d e =
  Refinement.method-signature-refinement-scope-eq (runtime-call-signature-refines {x = x} {i} w g p b d e)

all-index : ∀ {P : X → Y → Set} {xs ys y} → All₂ P xs ys → get ys i ≡ just y →
  Σ X λ x → (get xs i ≡ just x) × P x y
all-index {i = zero} (cons p _) refl = _ , refl , p
all-index {i = suc i} (cons _ ps) g = all-index {i = i} ps g

all-build : ∀ {P : X → Y → Set} (xs : List X) (ys : List Y) → length ys ≡ length xs →
  (∀ {i y} → get ys i ≡ just y → Σ X λ x → (get xs i ≡ just x) × P x y) → All₂ P xs ys
all-build [] [] refl f = nil
all-build (x ∷ xs) (y ∷ ys) e f with f {0} refl
... | .x , refl , p = cons p (all-build xs ys (un e) (λ {i} → f {suc i}))
  where
    un : ∀ {n m} → suc n ≡ suc m → n ≡ m
    un refl = refl

values : Config t s r h → this (vars r) ≡ just i → mutType h i ≡ just k → All₂ (Typed t h k) (vars r) s
values {s = s} {r} w g p = all-build (vars r) s (sizes w) (λ {i} → typed w g p {i})

live-values : All₂ (Typed t h k) vs s → All (Live h) vs
live-values nil = nil
live-values (cons {x = nullV} _ ps) = cons tt (live-values ps)
live-values {h = h} (cons {x = ref j} (_ , g , _) ps) = cons (gget-dom h j g) (live-values ps)

from-values : WFTable t → WFHeap t h → WFEnv t s → this (vars r) ≡ just i → mutType h i ≡ just k →
  All₂ (Typed t h k) (vars r) s → Config t s r h
from-values {t} {h} {s} {r = r} {i} {k} w heap wf g m ps with project-inv RT.qual h i m
... | _ , e , _ = config w heap wfR wf (sym (Forall2-length ps)) atIndex
  where
    wfR : WFREnv r h
    wfR = gget-dom (vars r) 0 (get-this-var-mapping-runtime-getVal {r = r} g) ,
      (i , g , gget-dom h i e) , live-values ps
    atIndex : ∀ {j u} → this (vars r) ≡ just j → mutType h j ≡ just u →
      ∀ {x a} → get s x ≡ just a → Σ Value λ v → (get (vars r) x ≡ just v) × Typed t h u v a
    atIndex l p {x} eq rewrite unique l g | unique p m = all-index {i = x} ps eq

extend-all : ∀ {P : X → Set} {xs x} → All P xs → P x → All P (snoc xs x)
extend-all nil a = cons a nil
extend-all (cons p ps) a = cons p (extend-all ps a)

extend-pairs : ∀ {P : X → Y → Set} {xs ys x y} → All₂ P xs ys → P x y → All₂ P (snoc xs x) (snoc ys y)
extend-pairs nil a = cons a nil
extend-pairs (cons p ps) a = cons p (extend-pairs ps a)

snoc-head : ∀ {xs : SEnv} → InDom xs 0 → InDom (snoc xs a) 0
snoc-head first = first

preservation-local-ok : Config t s r h → StmtType t s m (local a x) z → Eval t r h (local a x) ok r′ h′ → Config t z r′ h′
preservation-local-ok {r = r} w (tLocal (d , wf) a _ _) (localS _) with context w
... | _ , _ , g , p = from-values (tableOK w) (heapOK w) (snoc-head d , extend-all wf a)
  (trans (get-this-var-mapping-app-null-last (vars r)) g) p (extend-pairs (values w g p) tt)

assign-value : Config t s r h → this (vars r) ≡ just i → mutType h i ≡ just k → x ≢ 0 →
  get s x ≡ just a → Typed t h k v a → Config t s (update-r-env-value r x v) h
assign-value {s = s} {r} {x = x} {v = v} w g p n e tv =
  from-values (tableOK w) (heapOK w) (staticOK w) (trans (get-this-var-mapping-update-vars-nonzero r x v n) g) p
    (Forall2-update (values w g p) (gget-dom s x e) (λ { _ h → substVal (unique e h) tv }))
  where
    substVal : ∀ {a b : Ty} {P : Ty → Set} → a ≡ b → P a → P b
    substVal refl x = x

typed-sub : WFHeap t h → Typed t h k v a → Qualified t a b → Typed t h k v b
typed-sub {v = nullV} _ _ _ = tt
typed-sub {v = ref _} w a b = wf-r-typable-subtype w a b

preservation-varass-ok : Config t s r h → StmtType t s m (assign x e) z → Eval t r h (assign x e) ok r′ h′ → Config t z r′ h′
preservation-varass-ok {x = x} w (tAssign _ et _ n getX sub) (assignS {v = v} _ ev) with context w
... | _ , k , g , p = assign-value {x = x} {v = v} w g p n getX
  (typed-sub {k = k} {v = v} (heapOK w) (expr-eval-preservation g p w et ev) sub)
