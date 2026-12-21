module Dispatch where

open import Properties
open import Refinement using (view; method-signature-refinement-receiver-base)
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
    child par : MethodSig
    limit′ : QC
    p l : Q

Use : CT → QR → Nat → Set
Use t q c = Σ QC λ b → (bound t c ≡ just b) × InDom t c × Agrees q b

super-use : WFTable t → Base t c d → Use t q c → Use t q d
super-use w (identity _) u = u
super-use w (chain p r) u = super-use w r (super-use w p u)
super-use {t} {c} {d} w (extends dc dd e) (b , g , _ , a) with gget-Some dc | gget-Some dd
... | u , eu | v , ev with class-ok {i = c} w eu | parent-view {t} {c} eu e
...   | object no _ _ _ _ _ _ | eq = elim (clash no eq)
...   | derived sup _ _ _ _ inh | eq rewrite unique sup eq | eu | ev with g | inh
...     | refl | _ , _ , left refl , _ = _ , refl , dd , a
...     | refl | _ , _ , right z , _ = _ , refl , dd , dyn z
  where
    dyn : ∀ {b q} → b ≡ rdmC → Agrees q b
    dyn refl = dynamic

runtime-qualifier-agrees-with-super-bound : WFTable t → Base t c d → Use t q c → bound t d ≡ just limit′ → Agrees q limit′
runtime-qualifier-agrees-with-super-bound w p u e with super-use w p u
... | b , g , _ , a rewrite unique g e = a

adapt-agree : ∀ p → Agrees k limit′ →
  vpa-mutability-runtime k (view limit′ p) ≡ vpa-mutability-runtime k p
adapt-agree mut _ = refl
adapt-agree imm _ = refl
adapt-agree ro _ = refl
adapt-agree bot _ = refl
adapt-agree lost _ = refl
adapt-agree rdm dynamic = refl
adapt-agree rdm fixedM = refl
adapt-agree rdm fixedI = refl

override-parameter-qualifier-typable : ∀ p → Agrees k limit′ → Context q p k → view limit′ p ⊑ l → Context q l k
override-parameter-qualifier-typable {k} p g h r = widen {k = k} r (transport (adapt-agree p g) h)
  where
    transport : ∀ {q p l} → p ≡ l → Fits q l → Fits q p
    transport refl h = h

wf-r-typable-override-parameter : ∀ a → Agrees k limit′ → At t h i a k → Qualified t (adapt limit′ a) b → At t h i b k
wf-r-typable-override-parameter a g (o , e , b , q) r =
  o , e , chain b (qualified_type_subtype_base_subtype r) ,
  override-parameter-qualifier-typable (qual a) g q (qualified_type_subtype_q_subtype r)

override-return-qualifier-typable : ∀ p → Agrees k limit′ → Context q l k → l ⊑ view limit′ p → Context q p k
override-return-qualifier-typable {k} p g h r with widen {k = k} r h
... | z rewrite adapt-agree p g = z

wf-r-typable-override-return : ∀ b → Agrees k limit′ → At t h i a k → Qualified t a (adapt limit′ b) → At t h i b k
wf-r-typable-override-return b g (o , e , s , q) r =
  o , e , chain s (qualified_type_subtype_base_subtype r) ,
  override-return-qualifier-typable (qual b) g q (qualified_type_subtype_q_subtype r)

-- A return relative to the callee's receiver is observed by the caller.
return-rdm : ∀ k p {q u} → Context q p k → Context u rdm q →
  Context u (vpa-mutability-qq-abstract-state p rdm) k
return-rdm k p {mutR} r mutableV = rdm-read k p r hm
return-rdm k p {immR} r immutableV = rdm-read k p r hi

return-abs : ∀ k p l {q u} → Context q p k → Context u l q →
  Context u (vpa-mutability-qq-abstract-state p l) k
return-abs k p rdm = return-rdm k p
return-abs k p mut _ r = r
return-abs k p imm _ r = r
return-abs k p ro _ r = r
return-abs k p lost _ r = r
return-abs k p bot _ ()

return-ro : ∀ k p l {q u} → Context q p k → Context u l q →
  Context u (vpa-mutability-qq-readonly-state p l) k
return-ro k p rdm = return-rdm k p
return-ro k mut mut _ r = r
return-ro k imm mut _ _ = lostV
return-ro k ro mut _ _ = lostV
return-ro k rdm mut _ _ = lostV
return-ro k lost mut _ _ = lostV
return-ro k bot mut _ _ = lostV
return-ro k p imm _ r = r
return-ro k p ro _ r = r
return-ro k p lost _ r = r
return-ro k p bot _ ()

call-return-qualifier-typable-abstract : ∀ k p l {q u z} → Context q p k → Context u l q →
  vpa-mutability-qq-abstract-state p l ⊑ z → Context u z k
call-return-qualifier-typable-abstract k p l e f s = widen {k = k} s (return-abs k p l e f)

wf-r-typable-call-return-abstract : ∀ {resultTy} → mutType h i ≡ just q → At t h i a k → At t h j b q →
  Qualified t (vpa-mutability-tt-abstract-state a b) resultTy → At t h j resultTy k
wf-r-typable-call-return-abstract {h} {i} {a = a} {k} {b = b} m (o , e , _ , r) (v , g , base′ , w) sub
  rewrite unique m (project-get {h = h} {i} RT.qual e) =
  v , g , chain base′ (qualified_type_subtype_base_subtype sub) ,
  call-return-qualifier-typable-abstract k (qual a) (qual b) r w (qualified_type_subtype_q_subtype sub)

call-return-qualifier-typable-readonly : ∀ k p l {q u z} → Context q p k → Context u l q →
  vpa-mutability-qq-readonly-state p l ⊑ z → Context u z k
call-return-qualifier-typable-readonly k p l e f s = widen {k = k} s (return-ro k p l e f)

wf-r-typable-call-return-readonly : ∀ {resultTy} → mutType h i ≡ just q → At t h i a k → At t h j b q →
  Qualified t (vpa-mutability-tt-readonly-state a b) resultTy → At t h j resultTy k
wf-r-typable-call-return-readonly {h} {i} {a = a} {k} {b = b} m (o , e , _ , r) (v , g , base′ , w) sub
  rewrite unique m (project-get {h = h} {i} RT.qual e) =
  v , g , chain base′ (qualified_type_subtype_base_subtype sub) ,
  call-return-qualifier-typable-readonly k (qual a) (qual b) r w (qualified_type_subtype_q_subtype sub)

agree-at : WFTable t → WFHeap t h → baseType h i ≡ just c → mutType h i ≡ just q →
  Base t c d → bound t d ≡ just limit′ → Agrees q limit′
agree-at {h = h} {i} w heap g p sub b with project-inv RT.cls h i g
... | o , e , refl rewrite unique p (project-get {h = h} {i} RT.qual e) =
  runtime-qualifier-agrees-with-super-bound w sub (fst (heap {i} e)) b

convert-args : Agrees k limit′ → All₂ (Typed t h k) vs s →
  All₂ (λ p q → Qualified t (adapt limit′ p) q) s z → All₂ (Typed t h k) vs z
convert-args g nil nil = nil
convert-args g (cons {x = nullV} _ ps) (cons _ rels) = cons tt (convert-args g ps rels)
convert-args {h = h} g (cons {x = ref i} {y = a} p ps) (cons r rels) =
  cons (wf-r-typable-override-parameter {h = h} {i = i} a g p r) (convert-args g ps rels)

Frame : CT → Heap → Loc → List Value → MethodSig → Set
Frame t h i vs ms = Config t (frame ms) (env (ref i ∷ vs)) h

override-preserves-callee-frame : Frame t h i vs par → baseType h i ≡ just c → Base t c (cls (recv child)) →
  bound t (cls (recv child)) ≡ just limit′ → Base t (cls (recv child)) (cls (recv par)) →
  WFEnv t (frame child) → Compatible t limit′ child par → Frame t h i vs child
override-preserves-callee-frame {h = h} {i} {par = par} {child = child} w g sub b _ wf rel
  with receiver-mutability-exists-wf-renv (envOK w) refl
... | k , p with values w refl p | agree-at {i = i} (tableOK w) (heapOK w) g p sub b
...   | cons (o , e , _ , fit) ps | a rewrite unique g (project-get {h = h} {i} RT.cls e) =
  from-values (tableOK w) (heapOK w) wf refl p (cons
    (o , e , sub , override-parameter-qualifier-typable (qual (recv par)) a fit (Compatible.receiver rel))
    (convert-args a ps (Compatible.args rel)))

refinement-preserves-callee-frame : Refines t child par → Frame t h i vs par → baseType h i ≡ just c →
  Base t c (cls (recv child)) → Frame t h i vs child
refinement-preserves-callee-frame identical w _ _ = w
refinement-preserves-callee-frame (step b sub wf rel) w g p =
  override-preserves-callee-frame w g p b sub wf rel
refinement-preserves-callee-frame (compose f g) w e p =
  refinement-preserves-callee-frame f (refinement-preserves-callee-frame g w e
    (chain p (method-signature-refinement-receiver-base f (snd (base_subtype_domain p))))) e p

refinement-preserves-return-typability : Refines t child par →
  (∀ {d b} → Base t c d → bound t d ≡ just b → Agrees k b) →
  Base t c (cls (recv child)) → At t h i (ret child) k → At t h i (ret par) k
refinement-preserves-return-typability identical _ _ r = r
refinement-preserves-return-typability {par = par} {h = h} {i} (step b _ _ rel) agree s r =
  wf-r-typable-override-return {h = h} {i = i} (ret par) (agree s b) r (Compatible.returns rel)
refinement-preserves-return-typability {h = h} {i} (compose f g) agree s r =
  refinement-preserves-return-typability {h = h} {i = i} g agree
    (chain s (method-signature-refinement-receiver-base f (snd (base_subtype_domain s))))
    (refinement-preserves-return-typability {h = h} {i = i} f agree s r)

refinement-preserves-call-result-abstract : WFTable t → WFHeap t h → baseType h i ≡ just c →
  mutType h i ≡ just q → At t h i a k → Refines t child par → Base t c (cls (recv child)) →
  At t h j (ret child) q → Qualified t (vpa-mutability-tt-abstract-state a (ret par)) b → At t h j b k
refinement-preserves-call-result-abstract {h = h} {i = i} {j = j} w heap g m target refines sub result′ r =
  wf-r-typable-call-return-abstract {h = h} {i = i} {j = j} m target (refinement-preserves-return-typability {h = h} {i = j} refines
    (agree-at {i = i} w heap g m) sub result′) r

refinement-preserves-call-result-readonly : WFTable t → WFHeap t h → baseType h i ≡ just c →
  mutType h i ≡ just q → At t h i a k → Refines t child par → Base t c (cls (recv child)) →
  At t h j (ret child) q → Qualified t (vpa-mutability-tt-readonly-state a (ret par)) b → At t h j b k
refinement-preserves-call-result-readonly {h = h} {i = i} {j = j} w heap g m target refines sub result′ r =
  wf-r-typable-call-return-readonly {h = h} {i = i} {j = j} m target (refinement-preserves-return-typability {h = h} {i = j} refines
    (agree-at {i = i} w heap g m) sub result′) r
