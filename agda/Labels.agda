module Labels where

import Qualifiers
open import Immutable
open import Preservation
open import Reachability
open import Confinement using (wf-config-value-dom; snoc-origin; update-origin)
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

record Palette : Set₁ where
  constructor palette
  field
    Label : Set
    low top origin : Label
    Link : Label → Label → Set
    loop : ∀ x → Link x x
    fromLow : ∀ x → Link low x
    fromRoot : Link origin top
    closed : ∀ {x} → Link top x → x ≡ top
open Palette public

lower : ∀ {X : Set} → X → Maybe X → X
lower x nothing = x
lower x (just y) = y

enter : (P : Palette) → Label P → Palette
enter P x = palette (Maybe (Label P)) (just (low P)) nothing (just x)
  (λ a b → Link P (lower x a) (lower x b) × (a ≡ nothing → b ≡ nothing))
  (λ a → loop P (lower x a) , (λ e → e)) (λ b → fromLow P (lower x b) , (λ ()))
  (loop P x , (λ ())) (λ p → snd p refl)

record Paint (P : Palette) : Set where
  constructor paint
  field at : Loc → Label P
open Paint public

private
  variable
    P : Palette
    L M : Paint P
    p u′ : Q
    d′ : QF

Tag : (P : Palette) → Q → Label P → Set
Tag P mut x = x ≡ top P
Tag P imm x = x ≡ low P
Tag P rdm x = x ≡ origin P
Tag P ro x = ⊤
Tag P lost x = ⊤
Tag P bot x = Empty

Arc : (P : Palette) → Label P → Label P → QF → Set
Arc P x y mutF = Link P x y
Arc P x y immF = y ≡ low P
Arc P x y rdmF = y ≡ x
Arc P x y roF = ⊤

color : (P : Palette) → QC → Label P
color P mutC = top P
color P immC = low P
color P rdmC = origin P

Mark : Paint P → Value → Ty → Set
Mark L nullV a = ⊤
Mark {P} L (ref i) a = Tag P (qual a) (at L i)

Vars : Paint P → SEnv → REnv → Set
Vars {P} L s r = ∀ {x i a} → get s x ≡ just a → get (vars r) x ≡ just (ref i) → Tag P (qual a) (at L i)

record Graph {P : Palette} (L : Paint P) (t : CT) (h : Heap) : Set where
  constructor graph
  field
    frozen : ∀ {i c vs} → get h i ≡ just (obj (rt immR c) vs) → at L i ≡ low P
    edge : ∀ {i o f d j} → get h i ≡ just o → FieldLookup t (RT.cls (typeOf o)) f d →
      get (slots o) f ≡ just (ref j) → Arc P (at L i) (at L j) (FieldType.mutability (Field.kind d))
open Graph public

Ctx : Palette → REnv → Heap → Set
Ctx P r h = ∀ {i} → this (vars r) ≡ just i → mutType h i ≡ just immR → origin P ≡ low P

Keeps : Paint P → Heap → Paint P → Set
Keeps L h M = ∀ {i} → InDom h i → at M i ≡ at L i

Guards : Paint P → CT → Scope → Heap → Heap → Set
Guards {P} L t m h h′ = ∀ {i c f q vs} → at L i ≢ top P → get h i ≡ just (obj (rt q c) vs) →
  Guard t c f m → Unchanged h′ i (rt q c) vs f

record Outcome {P : Palette} (L : Paint P) (t : CT) (m : Scope) (h : Heap) (z : SEnv) (r′ : REnv) (h′ : Heap) : Set where
  constructor outcome
  field
    post : Paint P
    keeps : Keeps L h post
    graphOK : Graph post t h′
    varsOK : Vars post z r′
    guards : Guards L t m h h′
open Outcome public

tag-sub : ∀ P (x : Label P) → Tag P p x → p ⊑ u′ → Tag P u′ x
tag-sub P x t (same _) = t
tag-sub P x t read = tt
tag-sub P x () bottom

access : ∀ P (x : Label P) → Tag P p x → p ⊑ u′ → Ordinary u′
access P x t (same h) = h
access P x t read = Qualifiers.o
access P x () bottom

lifted : (L : Paint P) (i : Loc) → Paint (enter P (at L i))
lifted L i = paint (λ j → just (at L j))

lowered : (L : Paint P) (i : Loc) → Paint (enter P (at L i)) → Paint P
lowered L i M = paint (λ j → lower (at L i) (at M j))

lift-graph : ∀ {L : Paint P} (i : Loc) → Graph L t h → Graph (lifted L i) t h
lift-graph {P} {L = L} i g = graph (λ {j} e → lift just (frozen g {j} e)) go
  where
    up : ∀ x y d → Arc P x y d → Arc (enter P (at L i)) (just x) (just y) d
    up x y mutF r = r , λ ()
    up x y immF r = lift just r
    up x y rdmF r = lift just r
    up x y roF r = tt
    go = λ {j o f d k} e l r → up (at L j) (at L k) (FieldType.mutability (Field.kind d))
      (edge g {j} {o} {f} {d} {k} e l r)

lower-graph : (L : Paint P) (i : Loc) (M : Paint (enter P (at L i))) →
  Graph M t h → Graph (lowered L i M) t h
lower-graph {P} L i M g = graph (λ {j} e → lift (lower (at L i)) (frozen g {j} e)) go
  where
    down : ∀ x y d → Arc (enter P (at L i)) x y d → Arc P (lower (at L i) x) (lower (at L i) y) d
    down x y mutF r = fst r
    down x y immF r = lift (lower (at L i)) r
    down x y rdmF r = lift (lower (at L i)) r
    down x y roF r = tt
    go = λ {j o f d k} e l r → down (at M j) (at M k) (FieldType.mutability (Field.kind d))
      (edge g {j} {o} {f} {d} {k} e l r)


tag-read : ∀ P (x y : Label P) p d → Tag P p x → Arc P x y d →
  Tag P (vpa-mutability-stype-fld-readonly-state p d) y
tag-read P x y p immF _ e = e
tag-read P x y p roF _ e = tt
tag-read P x y mut mutF refl e = closed P e
tag-read P x y imm mutF _ _ = tt
tag-read P x y rdm mutF _ _ = tt
tag-read P x y ro mutF _ _ = tt
tag-read P x y lost mutF _ _ = tt
tag-read P x y bot mutF () _
tag-read P x y mut rdmF p e = trans e p
tag-read P x y imm rdmF p e = trans e p
tag-read P x y rdm rdmF p e = trans e p
tag-read P x y ro rdmF _ _ = tt
tag-read P x y lost rdmF _ _ = tt
tag-read P x y bot rdmF () _

tag-write : ∀ P (x y : Label P) p d → Tag P p x →
  Tag P (vpa-mutability-stype-fld-readonly-state p d) y →
  Ordinary (vpa-mutability-stype-fld-readonly-state p d) → Arc P x y d
tag-write P x y p immF _ e _ = e
tag-write P x y p roF _ e _ = tt
tag-write P x y mut mutF refl refl _ = loop P _
tag-write P x y imm mutF _ _ ()
tag-write P x y rdm mutF _ _ ()
tag-write P x y ro mutF _ _ ()
tag-write P x y lost mutF _ _ ()
tag-write P x y bot mutF () _ _
tag-write P x y mut rdmF p e _ = trans e (sym p)
tag-write P x y imm rdmF p e _ = trans e (sym p)
tag-write P x y rdm rdmF p e _ = trans e (sym p)
tag-write P x y ro rdmF _ _ ()
tag-write P x y lost rdmF _ _ ()
tag-write P x y bot rdmF () _ _

env-lift : ∀ (L M : Paint P) → Config t s r h → Vars L s r → Keeps L h M → Vars M s r
env-lift L M w var keep {x} {i} g v rewrite keep (wf-config-value-dom {x = x} w v) = var {x} g v

env-update : (L : Paint P) → Vars L s r → get s x ≡ just a → Mark L v a → Vars L s (update-r-env-value r x v)
env-update {s = s} {r} {x} {v = v} L var g mark {y} {j} e p with update-origin (vars r) x y v p
... | left h = var {y} e h
... | right (refl , refl) rewrite unique g e = mark

env-local : (L : Paint P) → Config t s r h → Vars L s r → (a : Ty) → Vars L (snoc s a) (env (snoc (vars r) nullV))
env-local {s = s} {r} L w var a {x} e p with snoc-origin s a {x} e | snoc-origin (vars r) nullV {x} p
... | _ | right (_ , ())
... | left g | left h = var {x} g h
... | right (eq , _) | left h = elim (Confinement.outside (gget-dom (vars r) x h) (le eq (sizes w)))
  where
    le : ∀ {a b c} → a ≡ b → b ≡ c → c ≤ a
    le refl refl = refl≤ _

mark-args : (L : Paint P) → Vars L s r → static-getType-list s xs ≡ just z →
  runtime-lookup-list r xs ≡ just vs → All₂ (Mark L) vs z
mark-args {s = s} {r} {xs} {z} {vs} L var es ev = Forall2-from-nth
  (trans (runtime-lookup-list-preserves-length r xs ev) (sym (static-getType-list-preserves-length s xs es))) go
  where
    go : ∀ {i v a} → InDom vs i → get vs i ≡ just v → get z i ≡ just a → Mark L v a
    go {v = nullV} _ _ _ = tt
    go {i} {ref j} _ g p with runtime-lookup-list-nth-zs {r} {xs} {i = i} ev g
    ... | x , e , l = var {x} (static-getType-list-index-strong {s} {xs} {i = i} es e p) l

read-view : Readonly m → (a : Ty) (d : Field) → qual (fieldType m a d) ≡
  vpa-mutability-stype-fld-readonly-state (qual a) (FieldType.mutability (Field.kind d))
read-view rs a d = refl
read-view ts a d = refl

expr-mark : (L : Paint P) → Config t s r h → Graph L t h → Vars L s r → Readonly m →
  ExprType t s m e a → EvalExpr t r h e v ok r h → Mark L v a
expr-mark {v = nullV} L w graph′ var safe et ev = tt
expr-mark {v = ref i} L w graph′ var safe (eVar {x} _ p) (varE e) = var {x} p e
expr-mark {P} {v = ref j} L w graph′ var safe (eField {x} {a} {f} {d} _ p l) (readE {i = i} e g u)
  with wf-config-variable-typable {x = x} w p e
... | _ , o , eq , sub , _ rewrite unique eq g | read-view safe a d =
  tag-read P (at L i) (at L j) (qual a) (FieldType.mutability (Field.kind d))
    (var {x} p e) (edge graph′ {i} {f = f} g (field-inheritance-subtyping sub l) u)

ctx-after : ∀ P → Config t s r h → Ctx P r h → StmtType t s m st z → Eval t r h st ok r′ h′ → Ctx P r′ h′
ctx-after {h = h} P w ctx typ ev {i} g mu with context w
... | j , k , e , p with unique (eval-stmt-preserves-receiver-addr-typed typ ev e) g
...   | refl = ctx e (eval-stmt-preserves-r-muttype-backwards ev mu (gget-dom h i (fst (snd (project-inv RT.qual h i p)))))

same-guards : ∀ (L : Paint P) → Guards L t m h h
same-guards L _ e _ = _ , e , refl
