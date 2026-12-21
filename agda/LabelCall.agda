module LabelCall where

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
private variable child par : MethodSig

argument-same : ∀ P (x y : Label P) p z → Tag P p x →
  Tag P (vpa-mutability-qq-readonly-state p z) y → Ordinary (vpa-mutability-qq-readonly-state p z) →
  Refinement.RB z → y ≡ x
argument-same P x y mut .rdm a b _ (left refl) = trans b (sym a)
argument-same P x y imm .rdm a b _ (left refl) = trans b (sym a)
argument-same P x y rdm .rdm a b _ (left refl) = trans b (sym a)
argument-same P x y ro .rdm a b () (left refl)
argument-same P x y lost .rdm a b () (left refl)
argument-same P x y bot .rdm () b _ (left refl)
argument-same P x y p .bot _ () _ (right refl)

indexed : ∀ {R : X → Y → Set} {as bs u} → All₂ R as bs → get as i ≡ just u →
  Σ Y λ v → (get bs i ≡ just v) × R u v
indexed {i = zero} (cons p _) refl = _ , refl , p
indexed {i = suc i} (cons _ ps) g = indexed {i = i} ps g

call-view : Readonly m → ∀ a b → callView m a b ≡ vpa-mutability-tt-readonly-state a b
call-view rs _ _ = refl
call-view ts _ _ = refl

argument-label : (L : Paint P) (i j f : Nat) (a : Ty) → Readonly m → Tag P (qual a) (at L i) →
  Refines t child par → All₂ (Mark L) vs s →
  All₂ (λ x y → Qualified t x (callView m a y)) s (params par) →
  get (params child) f ≡ just b → get vs f ≡ just (ref j) → qual b ≡ rdm → at L j ≡ at L i
argument-label {P} L i j f a safe recv′ rel marks sub p g eq with indexed {i = f} marks g
... | x , h , tag with indexed {i = f} sub h
...   | y , l , r rewrite call-view safe a y =
  let qs = qualified_type_subtype_q_subtype r in
  argument-same P (at L i) (at L j) (qual a) (qual y) recv′ (tag-sub P (at L j) tag qs)
    (access P (at L j) tag qs) (method-signature-refinement-parameter-rdm-or-bot {i = f} rel p l (left eq))

nonmut : ∀ {ms} → SafeRoots ms → get (frame ms) f ≡ just a → Nonmutable (qual a)
nonmut {f = zero} (h , _) refl = h
nonmut {f = suc i} (_ , hs) e = Forall-nth-error i hs e

imm-label : (L : Paint P) → Config t s r h → Graph L t h → get s x ≡ just a →
  get (vars r) x ≡ just (ref i) → qual a ≡ imm → at L i ≡ low P
imm-label {x = x} {a = ty .imm c} {i} L w g p l refl with wf-config-variable-typable {x = x} w p l
... | k , obj (rt .immR _) _ , e , _ , immutableV = frozen g {i} e

enter-env : (L : Paint P) → Config t s r h → Graph L t h → Vars L s r → Readonly m →
  StmtType t s m (call x n y xs) z → get (vars r) y ≡ just (ref i) → baseType h i ≡ just c → Find t c n u →
  runtime-lookup-list r xs ≡ just vs → Vars (lifted L i) (frame (sig u)) (env (ref i ∷ vs))
enter-env {P} {t} {s} {r} {h} {y = y} {xs} {i = i} {u = u} {vs} L w g var safe
  typ@(tCall {b = a} _ _ gy es _ find _ _ _ args _) v b lookup vals {f} {j} {a′} p l =
  check (nonmut {f = f} {ms = sig u} roots p)
  where
    roots = typed-safe-call-runtime-no-mutable-roots w typ safe v b lookup
    cfg = snd (snd (typed-call-has-wf-callee-frame w typ v b lookup vals))
    marks = mark-args {s = s} {r} {xs} L var es vals
    rel = runtime-call-signature-refines {x = y} {i = i} w gy v b lookup find
    same-at : ∀ f → get (frame (sig u)) f ≡ just a′ → get (ref i ∷ vs) f ≡ just (ref j) → qual a′ ≡ rdm → at L j ≡ at L i
    same-at zero e h _ = lift (at L) (ref-unique h refl)
    same-at (suc f) = argument-label L i j f a safe (var {y} gy v) rel marks args
    check′ : ∀ q → qual a′ ≡ q → Nonmutable q → Tag (enter P (at L i)) q (just (at L j))
    check′ ro _ nro = tt
    check′ lost _ nlost = tt
    check′ imm eq nimm = lift just (imm-label {x = f} L cfg g p l eq)
    check′ rdm eq nrdm = lift just (same-at f p l eq)
    check = check′ (qual a′) refl

call-ctx : (L : Paint P) (i : Loc) (vs : List Value) → Graph L t h → Ctx (enter P (at L i)) (env (ref i ∷ vs)) h
call-ctx {h = h} L i vs g refl mu with project-inv RT.qual h i mu
... | obj (rt .immR c) xs , e , refl = lift just (frozen g {i} e)

ResultTag : (P : Palette) → Label P → Label P → Q → Set
ResultTag P x y mut = y ≡ x
ResultTag P x y rdm = y ≡ x
ResultTag P x y imm = y ≡ low P
ResultTag P x y ro = ⊤
ResultTag P x y lost = ⊤
ResultTag P x y bot = Empty

collapse : ∀ P (x : Label P) y p → Tag (enter P x) p y → ResultTag P x (lower x y) p
collapse P x y mut refl = refl
collapse P x y rdm refl = refl
collapse P x y imm refl = refl
collapse P x y ro _ = tt
collapse P x y lost _ = tt
collapse P x y bot ()

post-sub : ∀ P (x y : Label P) → ResultTag P x y p → p ⊑ u′ → ResultTag P x y u′
post-sub P x y g (same _) = g
post-sub P x y g read = tt
post-sub P x y () bottom

post-bound : ∀ P (x y : Label P) b p → (b ≡ immC → x ≡ low P) → ResultTag P x y (view b p) → ResultTag P x y p
post-bound P x y b mut _ h = h
post-bound P x y b imm _ h = h
post-bound P x y b ro _ h = h
post-bound P x y b lost _ h = h
post-bound P x y b bot _ h = h
post-bound P x y mutC rdm _ h = h
post-bound P x y rdmC rdm _ h = h
post-bound P x y immC rdm f h = trans h (sym (f refl))

post-refine : ∀ P (x y : Label P) → Refines t child par → Base t c (cls (recv child)) →
  (∀ {d} → Base t c d → bound t d ≡ just immC → x ≡ low P) →
  ResultTag P x y (qual (ret child)) → ResultTag P x y (qual (ret par))
post-refine P x y identical sub imm′ h = h
post-refine {par = par} P x y (step {b = b} e _ _ w) sub imm′ h =
  post-bound P x y b (qual (ret par)) (λ eq → imm′ sub (trans e (lift just eq)))
    (post-sub P x y h (qualified_type_subtype_q_subtype (Compatible.returns w)))
post-refine P x y (compose f g) sub imm′ h =
  post-refine P x y g (chain sub (method-signature-refinement-receiver-base f (snd (base_subtype_domain sub))))
    imm′ (post-refine P x y f sub imm′ h)


post-view : ∀ P (x y : Label P) p u → Tag P p x → ResultTag P x y u →
  Tag P (vpa-mutability-qq-readonly-state p u) y
post-view P x y p imm _ h = h
post-view P x y p ro _ h = tt
post-view P x y p lost _ h = tt
post-view P x y p bot _ ()
post-view P x y mut mut g e = trans e g
post-view P x y rdm mut _ _ = tt
post-view P x y imm mut _ _ = tt
post-view P x y lost mut _ _ = tt
post-view P x y ro mut _ _ = tt
post-view P x y bot mut () _
post-view P x y mut rdm g e = trans e g
post-view P x y imm rdm g e = trans e g
post-view P x y rdm rdm g e = trans e g
post-view P x y ro rdm _ _ = tt
post-view P x y lost rdm _ _ = tt
post-view P x y bot rdm () _

imm-bound : (L : Paint P) → Config t s r h → Graph L t h → baseType h i ≡ just c →
  Base t c d → bound t d ≡ just immC → at L i ≡ low P
imm-bound {h = h} {i} L w g b sub e with project-inv RT.cls h i b
... | obj (rt q c) vs , l , refl with runtime-qualifier-agrees-with-super-bound (tableOK w) sub (fst (heapOK w {i} l)) e
...   | fixedI = frozen g {i} l

lower-keeps : (L : Paint P) (i : Loc) (N : Paint (enter P (at L i))) →
  Keeps (lifted L i) h N → Keeps L h (lowered L i N)
lower-keeps L i N keep d = lift (lower (at L i)) (keep d)

call-env : (L : Paint P) (i : Loc) (N : Paint (enter P (at L i))) (v : Value) →
  Config t s r h → Graph L t h → Vars L s r → Readonly m → StmtType t s m (call x n y xs) z →
  get (vars r) y ≡ just (ref i) → baseType h i ≡ just c → Find t c n u →
  Keeps (lifted L i) h N → Mark N v (ret (sig u)) → Vars (lowered L i N) z (update-r-env-value r x v)
call-env {P} {t} {s} {r} {h} {x = x} {y = y} {u = u} L i N v w g var safe
  (tCall {a = a} {b = b} {u = l} _ gx gy _ _ find _ sub _ _ _) val base′ dyn keep mark {j}
  rewrite call-view safe b (ret (sig l)) =
  env-update {s = s} {r} {x} {v = v} lowerMap
    (λ {z} → env-lift L lowerMap w var (lower-keeps L i N keep) {z}) gx (resultMark v mark) {j}
  where
    lowerMap = lowered L i N
    path = selected (tableOK w) (r-basetype-in-dom {i = i} (heapOK w) base′) dyn
    rel = runtime-call-signature-refines {x = y} {i = i} w gy val base′ dyn find
    resultMark : ∀ v → Mark N v (ret (sig u)) → Mark lowerMap v a
    resultMark nullV _ = tt
    resultMark (ref j) tag =
      let p = collapse P (at L i) (at N j) (qual (ret (sig u))) tag
          z = post-refine P (at L i) (at lowerMap j) rel (declaring (fst (snd path)) (snd (snd path)))
                (imm-bound {i = i} L w g base′) p
      in tag-sub P (at lowerMap j) (post-view P (at L i) (at lowerMap j) (qual b) (qual (ret (sig l))) (var {y} gy val) z)
           (qualified_type_subtype_q_subtype sub)

marked-result : (L : Paint P) → (wf : WFMethod t d u) → Vars L (output wf) r →
  get (vars r) (result (body u)) ≡ just v → Mark L v (ret (sig u))
marked-result {v = nullV} L wf var e = tt
marked-result {P} {u = u} {v = ref j} L wf var e = tag-sub P (at L j)
  (var {result (body u)} (readOK wf) e) (qualified_type_subtype_q_subtype (returnOK wf))
