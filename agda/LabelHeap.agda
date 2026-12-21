module LabelHeap where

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

-- Transfer a marked argument through constructor adaptation.
adapt-id : ∀ p → view rdmC p ≡ p
adapt-id mut = refl
adapt-id imm = refl
adapt-id rdm = refl
adapt-id ro = refl
adapt-id lost = refl
adapt-id bot = refl

adapt-sub : ∀ P (x : Label P) b → Tag P (view b p) x → p ⊑ u′ → Tag P (view b u′) x
adapt-sub P x b h (same _) = h
adapt-sub P x b h read = tt
adapt-sub P x b () bottom

init-tag : ∀ P (x : Label P) b d p u → vpa-mutability-bound (classQ b) d ≡ classQ b →
  Tag P (view b p) x → view d p ⊑ view d u → Tag P (view b u) x
init-tag P x mutC mutC p u eq h r = tag-sub P x h r
init-tag P x immC immC p u eq h r = tag-sub P x h r
init-tag P x b rdmC p u eq h r rewrite adapt-id p | adapt-id u = adapt-sub P x b h r

init-edge : ∀ P (x : Label P) b d → Tag P (view b (fieldQ d)) x → Arc P (color P b) x d
init-edge P x mutC mutF refl = loop P _
init-edge P x immC mutF h = fromLow P x
init-edge P x rdmC mutF refl = fromRoot P
init-edge P x b immF h = h
init-edge P x mutC rdmF h = h
init-edge P x immC rdmF h = h
init-edge P x rdmC rdmF h = h
init-edge P x b roF h = tt

BoundSlot : Paint P → QC → Value → Field → Set
BoundSlot L b nullV d = ⊤
BoundSlot {P} L b (ref i) d = Arc P (color P b) (at L i) (FieldType.mutability (Field.kind d))

init-slots : (L : Paint P) (b d : QC) (ps : SEnv) → ∀ {fs} →
  vpa-mutability-bound (classQ b) d ≡ classQ b → All₂ (Mark L) vs s →
  All₂ (Qualified t) s (map (adapt b) ps) → All₂ (initField t d) ps fs → All₂ (BoundSlot L b) vs fs
init-slots L b d [] eq nil nil nil = nil
init-slots L b d (p ∷ ps) eq (cons {x = nullV} _ ms) (cons _ sub) (cons _ rules) =
  cons tt (init-slots L b d ps eq ms sub rules)
init-slots {P} L b d (p ∷ ps) eq (cons {x = ref j} h ms) (cons r sub) (cons {y = fld (ft _ u _) _} rule rules) =
  cons (init-edge P (at L j) b u
    (init-tag P (at L j) b d (qual p) (fieldQ u) eq (tag-sub P (at L j) h (qualified_type_subtype_q_subtype r))
      (qualified_type_subtype_q_subtype rule))) (init-slots L b d ps eq ms sub rules)

fresh-paint : Paint P → Loc → QC → Paint P
fresh-paint {P} L n b = paint choose
  where
    choose : Loc → Label P
    choose i with nat-eq i n
    ... | left _ = color P b
    ... | right _ = at L i

fresh-at : (L : Paint P) (n : Loc) (b : QC) → at (fresh-paint L n b) n ≡ color P b
fresh-at L n b with nat-eq n n
... | left _ = refl
... | right ne = elim (ne refl)

old-at : (L : Paint P) (h : Heap) (b : QC) → Keeps L h (fresh-paint L (length h) b)
old-at L h b {i} d with nat-eq i (length h)
... | left e = elim (Confinement.outside d (le e))
  where
    le : ∀ {x y} → x ≡ y → y ≤ x
    le refl = refl≤ _
... | right _ = refl

new-imm : ∀ P k b → (k ≡ immR → origin P ≡ low P) → vpa-mutability-object-creation k b ≡ immR → color P b ≡ low P
new-imm P k immC p _ = refl
new-imm P k rdmC p e = p e

tag-color : ∀ P b → Tag P (classQ b) (color P b)
tag-color P mutC = refl
tag-color P immC = refl
tag-color P rdmC = refl

append-graph : ∀ (L M : Paint P) {b fs} → WFHeap t h → Graph L t h → Keeps L h M →
  at M (length h) ≡ color P b → (q ≡ immR → color P b ≡ low P) →
  CollectFields t c fs → All₂ (BoundSlot M b) vs fs → Graph M t (snoc h (obj (rt q c) vs))
append-graph {P} {t} {h} {q} {c} {vs} L M {b} heap g keep freshEq immEq coll all = graph freeze edges
  where
    freshObject = obj (rt q c) vs
    freeze : ∀ {i d ws} → get (snoc h freshObject) i ≡ just (obj (rt immR d) ws) → at M i ≡ low P
    freeze {i} e with snoc-origin h freshObject {i} e
    ... | left l = trans (keep (gget-dom h i l)) (frozen g {i} l)
    ... | right (refl , eq) = trans freshEq (immEq (lift (λ x → RT.qual (typeOf x)) eq))
    edges : ∀ {i u f d j} → get (snoc h freshObject) i ≡ just u → FieldLookup t (RT.cls (typeOf u)) f d →
      get (slots u) f ≡ just (ref j) → Arc P (at M i) (at M j) (FieldType.mutability (Field.kind d))
    edges {i} {u} {f} {d} {j} e l p with snoc-origin h freshObject {i} e
    ... | left r rewrite keep (gget-dom h i r) | keep (Confinement.wf-raw-edge-target-dom {i = i} heap (u , f , r , p)) =
      edge g {i} {f = f} r l p
    ... | right (refl , refl) with l
    ...   | found cf h′ rewrite collect-fields-deterministic-rel cf coll | freshEq = Forall2-nth-error f all p h′

new-labels : (L : Paint P) → Config t s r h → Graph L t h → Vars L s r → Ctx P r h →
  StmtType t s m (new x b′ c xs) z → Eval t r h (new x b′ c xs) ok r′ h′ → Outcome L t m h z r′ h′
new-labels {P} {t} {s} {r} {h} {x = x} {b′} {c} {xs} L w graph′ var ctx
  (tNew {h = ctorSig d ps} _ gx es _ lookup n eq sub res)
  (newS {i = i} {vs} {k} getR vals mu) with constructor-lookup-wf (tableOK w) (constructor-sig-lookup-dom {t} {c} lookup) lookup
... | _ , _ , fs , coll , _ , rules =
  let M = fresh-paint L (length h) b′
      keep = old-at L h b′
      now = env-lift L M w var keep
      args = mark-args {s = s} {r} {xs} M (λ {j} → now {j}) es vals
      init = init-slots M b′ d ps eq args sub rules
      freshEq = fresh-at L (length h) b′
      lowEq = new-imm P k b′ (λ e → ctx {i} (this-ref r getR) (trans mu (lift just e)))
      hp = append-graph {q = vpa-mutability-object-creation k b′} L M {b′} (heapOK w) graph′ keep freshEq lowEq coll init
      newObj = obj (rt (vpa-mutability-object-creation k b′) c) vs
  in outcome M keep hp
    (λ {j} → env-update {s = s} {r} {x} {v = ref (length h)} M (λ {l} → now {l}) gx
      (tag-sub P (at M (length h)) (tagged P b′ freshEq) (qualified_type_subtype_q_subtype res)) {j})
    (λ {j} _ e _ → _ , runtime-getObj-app-left newObj (gget-dom h j e) e , refl)
  where
    tagged : ∀ P b {y} → y ≡ color P b → Tag P (classQ b) y
    tagged P b refl = tag-color P b



private variable fd′ : Field

put-graph : (L : Paint P) → Graph L t h → get h i ≡ just o → FieldLookup t (RT.cls (typeOf o)) f fd′ →
  (∀ {j} → v ≡ ref j → Arc P (at L i) (at L j) (FieldType.mutability (Field.kind fd′))) →
  Graph L t (updateField h i f v)
put-graph {P} {t} {h} {i} {o} {f} {d} {v} L g e lookup arc rewrite e = graph freeze edges
  where
    changedObj = obj (typeOf o) (update f v (slots o))
    freeze : ∀ {j c ws} → get (update i changedObj h) j ≡ just (obj (rt immR c) ws) → at L j ≡ low P
    freeze {j} p with update-origin h i j changedObj p
    ... | left l = frozen g {j} l
    ... | right (refl , eq) with lift typeOf eq
    ...   | refl = frozen g {i} e
    edges : ∀ {j u x b l} → get (update i changedObj h) j ≡ just u → FieldLookup t (RT.cls (typeOf u)) x b →
      get (slots u) x ≡ just (ref l) → Arc P (at L j) (at L l) (FieldType.mutability (Field.kind b))
    edges {j} {u} {x} p r s with update-origin h i j changedObj p
    ... | left l = edge g {j} {f = x} l r s
    ... | right (refl , refl) with update-origin (slots o) f x v s
    ...   | left l = edge g {i} {f = x} e r l
    ...   | right (refl , eq) rewrite field-lookup-deterministic-rel r lookup = arc eq

must-mut : ∀ p a → vpa-assignability p a ≡ assignable → (a ≡ final) ⊎ (a ≡ rda) → p ≡ mut
must-mut p .final e (left refl) with p | e
... | mut | ()
... | imm | ()
... | rdm | ()
... | ro | ()
... | lost | ()
... | bot | ()
must-mut mut .rda e (right refl) = refl

guard-mut : ∀ {p a} → mode m p a ≡ assignable → Assignability t c f a → Guard t c f m → p ≡ mut
guard-mut {m = m} {p = p} {a} e r (left (left g)) =
  must-mut p a (allowed-mode m p a e) (left (sf-assignability-deterministic-rel r g))
guard-mut {m = m} {p = p} {a} e r (left (right g)) =
  must-mut p a (allowed-mode m p a e) (right (sf-assignability-deterministic-rel r g))
guard-mut {p = p} {a} e r (right cs) = strict-mut p a e
guard-mut {p = p} {a} e r (right ts) = strict-mut p a e

write-labels : (L : Paint P) → Config t s r h → Graph L t h → Vars L s r → Readonly m →
  StmtType t s m (write x f y) z → Eval t r h (write x f y) ok r h′ → Outcome L t m h z r h′
write-labels {P} {t} {s} {r} {h} {m} {x} {f} {y} L w g var safe
  (tWrite {a = a} {b} {f = fd} {m = aa} _ gx gy _ l assign′ sub ok′)
  (writeS {i = i} {o} {v = v} rx getO _ _ ry out)
  with wf-config-variable-typable {x = x} w gx rx
... | _ , obj′ , e , sub′ , _ rewrite unique e getO | write-heap out =
  outcome L (λ _ → refl) (put-graph {i = i} {f = f} {v = v} L g getO (field-inheritance-subtyping sub′ l) arc)
    var protect
  where
    arc : ∀ {j} → v ≡ ref j → Arc P (at L i) (at L j) (FieldType.mutability (Field.kind fd))
    arc {j} refl with qualified_type_subtype_q_subtype sub
    ... | qs rewrite read-view safe a fd =
      tag-write P (at L i) (at L j) (qual a) (FieldType.mutability (Field.kind fd)) (var {x} gx rx)
        (tag-sub P (at L j) (var {y} gy ry) qs) (access P (at L j) (var {y} gy ry) qs)
    protect : Guards L t m h (updateField h i f v)
    protect {j} {c} {index} no p guard = unchanged-write {h} {i} {i = j} {index = f} {index} {v} getO p ne
      where
        ne : i ≡ j → f ≢ index
        ne refl refl with unique getO p
        ... | refl = no (as-mut (qual a) (var {x} gx rx)
          (guard-mut {m = m} {p = qual a} ok′ (sf-assignability-subtyping sub′ assign′) guard))
          where
            as-mut : ∀ p → Tag P p (at L i) → p ≡ mut → at L i ≡ top P
            as-mut .mut z refl = z
