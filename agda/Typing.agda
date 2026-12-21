module Typing where

open import Syntax
open import Subtyping
open import Helpers
open import ViewpointAdaptation
open import Lookup
open Ty
open MethodSig hiding (name)
open Method

private
  variable
    t : CT
    c d i : Nat
    k : Class
    u v : Method
    s z : SEnv
    mt : Scope
    st : Stmt

adapt : QC → Ty → Ty
adapt b x = ty (vpa-mutability-qq-abstract-state (classQ b) (qual x)) (cls x)

frame : MethodSig → SEnv
frame m = recv m ∷ params m

record Compatible (t : CT) (b : QC) (x y : MethodSig) : Set where
  constructor compatible
  field
    names : MethodSig.name x ≡ MethodSig.name y
    scopes : scope x ≡ scope y
    returns : Qualified t (ret x) (adapt b (ret y))
    args : All₂ (λ p q → Qualified t (adapt b p) q) (params y) (params x)
    receiver : qual (adapt b (recv y)) ⊑ qual (recv x)

data Refines (t : CT) : MethodSig → MethodSig → Set where
  identical : ∀ {x} → Refines t x x
  step : ∀ {x y b} → bound t (cls (recv x)) ≡ just b → Base t (cls (recv x)) (cls (recv y)) →
    WFEnv t (frame x) → Compatible t b x y → Refines t x y
  compose : ∀ {x y z} → Refines t x y → Refines t y z → Refines t x z

data Nonmutable : Q → Set where
  nro : Nonmutable ro
  nlost : Nonmutable lost
  nrdm : Nonmutable rdm
  nimm : Nonmutable imm

SafeRoots : MethodSig → Set
SafeRoots m = Nonmutable (qual (recv m)) × All (λ p → Nonmutable (qual p)) (params m)

fieldType : Scope → Ty → Field → Ty
fieldType mt x (fld (ft a q c) _) = ty (view mt (qual x) q) c
  where
    view : Scope → Q → QF → Q
    view abstractS = vpa-mutability-stype-fld-abstract-state
    view concreteS = vpa-mutability-stype-fld-abstract-state
    view readonlyS = vpa-mutability-stype-fld-readonly-state
    view transitiveS = vpa-mutability-stype-fld-readonly-state

mode : Scope → Q → A → A
mode abstractS = vpa-assignability
mode concreteS = vpa-assignability-cs-ts
mode readonlyS = vpa-assignability
mode transitiveS = vpa-assignability-cs-ts

data ExprType (t : CT) (s : SEnv) (mt : Scope) : Expr → Ty → Set where
  eNull : ∀ {q c} → WFEnv t s → InDom t c → ExprType t s mt null (ty q c)
  eVar : ∀ {x a} → WFEnv t s → get s x ≡ just a → ExprType t s mt (variableAt x) a
  eField : ∀ {x a i f} → WFEnv t s → get s x ≡ just a → FieldLookup t (cls a) i f →
    ExprType t s mt (fieldAt x i) (fieldType mt a f)

data Allowed : Scope → Scope → Set where
  absCall : ∀ {m} → Allowed abstractS m
  conCall : ∀ {m} → ScopeSub m concreteS → Allowed concreteS m
  roCall : ∀ {m n} → Readonly n → Readonly m → ScopeSub m n → Allowed n m

callView : Scope → Ty → Ty → Ty
callView abstractS = vpa-mutability-tt-abstract-state
callView concreteS = vpa-mutability-tt-abstract-state
callView readonlyS = vpa-mutability-tt-readonly-state
callView transitiveS = vpa-mutability-tt-readonly-state

Receiver : CT → Scope → Ty → Ty → Set
Receiver t m a b = Qualified t a (callView m a b) ⊎
  ((qual a ≡ ro) × (qual b ≡ rdm) × Base t (cls a) (cls b))

data StmtType (t : CT) (s : SEnv) (mt : Scope) : Stmt → SEnv → Set where
  tSkip : WFEnv t s → StmtType t s mt skip s
  tLocal : ∀ {x a} → WFEnv t s → WFType t a → get s x ≡ nothing → get (snoc s a) x ≡ just a →
    StmtType t s mt (local a x) (snoc s a)
  tAssign : ∀ {x e a r b} → WFEnv t s → ExprType t s mt e a → get s 0 ≡ just r → x ≢ 0 →
    get s x ≡ just b → Qualified t a b → StmtType t s mt (assign x e) s
  tWrite : ∀ {x i y a b r f m} → WFEnv t s → get s x ≡ just a → get s y ≡ just b → get s 0 ≡ just r →
    FieldLookup t (cls a) i f → Assignability t (cls a) i m → Qualified t b (fieldType mt a f) →
    mode mt (qual a) m ≡ assignable → StmtType t s mt (write x i y) s
  tNew : ∀ {x q c xs a as r h} → WFEnv t s → get s x ≡ just a → static-getType-list s xs ≡ just as →
    get s 0 ≡ just r → ctorType t c ≡ just h → x ≢ 0 → vpa-mutability-bound (classQ q) (CtorSig.bound h) ≡ classQ q →
    All₂ (Qualified t) as (map (adapt q) (CtorSig.params h)) → Qualified t (ty (classQ q) c) a →
    StmtType t s mt (new x q c xs) s
  tCall : ∀ {x i y xs a b as r u} → WFEnv t s → get s x ≡ just a → get s y ≡ just b →
    static-getType-list s xs ≡ just as → get s 0 ≡ just r → Find t (cls b) i u → x ≢ 0 →
    Qualified t (callView mt b (ret (sig u))) a → Receiver t mt b (recv (sig u)) →
    All₂ (λ p q → Qualified t p (callView mt b q)) as (params (sig u)) → Allowed mt (scope (sig u)) →
    StmtType t s mt (call x i y xs) s
  tSeq : ∀ {a b y z} → WFEnv t s → StmtType t s mt a y → StmtType t y mt b z → StmtType t s mt (seq a b) z

stmt-typing-wf-env : StmtType t s mt st z → WFEnv t s
stmt-typing-wf-env (tSkip w) = w
stmt-typing-wf-env (tLocal w _ _ _) = w
stmt-typing-wf-env (tAssign w _ _ _ _ _) = w
stmt-typing-wf-env (tWrite w _ _ _ _ _ _ _) = w
stmt-typing-wf-env (tNew w _ _ _ _ _ _ _ _) = w
stmt-typing-wf-env (tCall w _ _ _ _ _ _ _ _ _ _) = w
stmt-typing-wf-env (tSeq w _ _) = w

record WFMethod (t : CT) (c : Nat) (u : Method) : Set where
  constructor wellMethod
  field
    resultOK : WFType t (ret (sig u))
    output : SEnv
    returned : Ty
    codeOK : StmtType t (frame (sig u)) (scope (sig u)) (MethodBody.code (body u)) output
    indexOK : InDom output (MethodBody.result (body u))
    readOK : get output (MethodBody.result (body u)) ≡ just returned
    returnOK : Qualified t returned (ret (sig u))
    overrideOK : ∀ {k d v b} → get t c ≡ just k → super k ≡ just d → bound t c ≡ just b →
      Find t d (name u) v → Compatible t b (sig u) (sig v)
    receiverOK : cls (recv (sig u)) ≡ c
    rootsOK : Readonly (scope (sig u)) → SafeRoots (sig u)

wf-method-receiver-class : WFMethod t c u → cls (recv (sig u)) ≡ c
wf-method-receiver-class = WFMethod.receiverOK

wf-method-readonly-roots : WFMethod t c u → Readonly (scope (sig u)) → SafeRoots (sig u)
wf-method-readonly-roots = WFMethod.rootsOK

data Distinct : List Nat → Set where
  empty : Distinct []
  fresh : ∀ {x xs} → All (x ≢_) xs → Distinct xs → Distinct (x ∷ xs)

rootCtor : CT → Nat → Ctor → Set
rootCtor t c h = (parent t c ≡ nothing) × (ctorDef t c ≡ just h) ×
  (just (CtorSig.bound (Ctor.sig h)) ≡ bound t c) × (CtorSig.params (Ctor.sig h) ≡ []) × CollectFields t c []

initField : CT → QC → Ty → Field → Set
initField t b a (fld (ft _ q c) _) = Qualified t (adapt b a) (ty (vpa-mutability-constructor-fld b q) c)

WFCtor : CT → Nat → CtorSig → Set
WFCtor t c (ctorSig b ps) = (bound t c ≡ just b) × All (WFType t) ps ×
  (Σ (List Field) λ fs → CollectFields t c fs × (length ps ≡ length fs) × All₂ (initField t b) ps fs)

cid : Class → Nat
cid k = ClassSig.name (Class.sig k)

limit : Class → QC
limit k = ClassSig.bound (Class.sig k)

inherited : CT → Class → Maybe QC → Set
inherited t k nothing = CollectFields t (cid k) []
inherited t k (just b) = Σ (List Field) λ fs → CollectFields t (cid k) fs ×
  ((limit k ≡ b) ⊎ (b ≡ rdmC)) × All (WFField t) fs

data WFClass (t : CT) (k : Class) : Set where
  object : super k ≡ nothing → limit k ≡ rdmC → fields k ≡ [] → own k ≡ [] →
    rootCtor t (cid k) (ClassBody.init (Class.body k)) → All (WFField t) (fields k) →
    Distinct (map name (own k)) → WFClass t k
  derived : ∀ {d} → super k ≡ just d → suc d ≤ cid k →
    WFCtor t (cid k) (Ctor.sig (ClassBody.init (Class.body k))) →
    All (WFMethod t (cid k)) (own k) → Distinct (map name (own k)) →
    inherited t k (bound t d) → WFClass t k

record WFTable (t : CT) : Set where
  constructor wellTable
  field
    classes : All (WFClass t) t
    atZero : Σ Class λ k → (get t 0 ≡ just k) × (super k ≡ nothing)
    nonzero : ∀ {i k} → suc 0 ≤ i → get t i ≡ just k → super k ≢ nothing
    matches : ∀ {i k} → get t i ≡ just k → cid k ≡ i

find-class-cname-consistent : WFTable t → get t i ≡ just k → cid k ≡ i
find-class-cname-consistent {i = i} w = WFTable.matches w {i}

class-ok : WFTable t → get t i ≡ just k → WFClass t k
class-ok {i = i} w = Forall-nth-error i (WFTable.classes w)

parent-implies-strict-ordering : WFTable t → InDom t c → get t c ≡ just k → super k ≡ just d → suc d ≤ c
parent-implies-strict-ordering {c = c} w dom e s with class-ok {i = c} w e
... | object h _ _ _ _ _ _ = elim (clash h s)
... | derived p lt _ _ _ _ rewrite WFTable.matches w {c} e | unique p s = lt

collect-fields-exists : WFTable t → InDom t c → Σ (List Field) (CollectFields t c)
collect-fields-exists {c = c} w dom with gget-Some dom
... | k , e with class-ok {i = c} w e
...   | object p _ _ _ _ _ _ = [] , root e p
...   | derived _ _ (_ , _ , fs , r , _) _ _ _ rewrite WFTable.matches w {c} e = fs , r

find-overriding-method-deterministic : WFTable t → InDom t c → Find t c i u → Find t c i v → u ≡ v
find-overriding-method-deterministic _ _ = find-method-with-name-deterministic

data Member {X : Set} (x : X) : List X → Set where
  hd : ∀ {xs} → Member x (x ∷ xs)
  tl : ∀ {y xs} → Member x xs → Member x (y ∷ xs)

select : ∀ {X : Set} {x xs} {P : X → Set} → All P xs → Member x xs → P x
select (cons p _) hd = p
select (cons _ ps) (tl h) = select ps h

search-member : (ms : List Method) (i : Nat) → search ms i ≡ just u → Member u ms
search-member (v ∷ vs) i e with nat-eq (name v) i
... | left _ with e
...   | refl = hd
search-member (v ∷ vs) i e | right _ = tl (search-member vs i e)

method-lookup-wf-class : WFTable t → InDom t c → get t c ≡ just k → Member u (own k) → WFMethod t c u
method-lookup-wf-class {c = c} w dom e mem with class-ok {i = c} w e
... | object _ _ _ no _ _ _ rewrite no = elim (absent-member mem)
  where
    absent-member : ∀ {x : Method} → Member x [] → Empty
    absent-member ()
... | derived _ _ _ ms _ _ rewrite WFTable.matches w {c} e = select ms mem

weaken-dom : ∀ {X : Set} {xs : List X} → suc d ≤ c → InDom xs c → InDom xs d
weaken-dom {d = zero} (s≤s _) (next _) = first
weaken-dom {d = suc d} (s≤s h) (next p) = next (weaken-dom h p)

method-lookup-in-wellformed-inherited : WFTable t → InDom t c → Find t c i u →
  Σ Nat λ d → Σ Class λ k → Base t c d × (get t d ≡ just k) × Member u (own k) × WFMethod t d u
method-lookup-in-wellformed-inherited {c = c} {i = i} w dom (here {k} e p) =
  let h = search-member (own k) i p in c , k , identity dom , e , h , method-lookup-wf-class w dom e h
method-lookup-in-wellformed-inherited {t} {c} w dom (above {k} {d} e _ s r)
  with weaken-dom (parent-implies-strict-ordering w dom e s) dom
... | dd with method-lookup-in-wellformed-inherited w dd r
...   | j , l , b , g , h , m = j , l , chain (extends dom dd eq) b , g , h , m
  where
    eq : parent t c ≡ just d
    eq rewrite e = s

-- Lookup and refinement travel together down a chain of subclasses.
dispatch : WFTable t → Base t c d → Find t d i v →
  Σ Method λ u → Find t c i u × Refines t (sig u) (sig v)
dispatch w (identity _) h = _ , h , identical
dispatch w (chain p q) h with dispatch w q h
... | _ , m , r with dispatch w p m
...   | u , g , s = u , g , compose s r
dispatch {t} {c} {d} {i} w (extends dom dd p) h with gget-Some dom
... | k , e with search (own k) i in g
...   | nothing = _ , above e g (parent-view {t} {c} e p) h , identical
...   | just u = u , here e g , proof
  where
    wu = method-lookup-wf-class w dom e (search-member (own k) i g)
    bnd : bound t c ≡ just (limit k)
    bnd rewrite e = refl
    exact : ∀ {v} → Find t d i v → Find t d (name u) v
    exact r rewrite gget-method-name-consistent (own k) i g = r
    refine : ∀ {v} → Find t d i v → Refines t (sig u) (sig v)
    refine r with method-lookup-in-wellformed-inherited w dd r
    ... | j , l , b , _ , _ , wv =
      step (change (WFMethod.receiverOK wu) bnd)
        (bases (WFMethod.receiverOK wu) (WFMethod.receiverOK wv) (chain (extends dom dd p) b))
        (stmt-typing-wf-env (WFMethod.codeOK wu))
        (WFMethod.overrideOK wu e (parent-view {t} {c} e p) bnd (exact r))
      where
        change : ∀ {x} → x ≡ c → bound t c ≡ just (limit k) → bound t x ≡ just (limit k)
        change refl b = b
        bases : ∀ {x y} → x ≡ c → y ≡ j → Base t c j → Base t x y
        bases refl refl z = z
    proof = refine h

method-inheritance-exists : WFTable t → Base t c d → Find t d i v → Σ Method (Find t c i)
method-inheritance-exists w b h with dispatch w b h
... | u , g , _ = u , g

method-signature-refines-subtype : WFTable t → Base t c d → Find t c i u → Find t d i v →
  Refines t (sig u) (sig v)
method-signature-refines-subtype w b g h with dispatch w b h
... | u , e , r rewrite find-method-with-name-deterministic e g = r
