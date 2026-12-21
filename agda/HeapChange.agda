module HeapChange where

import Qualifiers
open import Properties
open import Dispatch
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
    a b sTy : Ty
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

-- Heap extension allows field changes but preserves the runtime type
-- of every old object.
Ext : Heap → Heap → Set
Ext h h′ = ∀ {i a vs} → get h i ≡ just (obj a vs) → Σ (List Value) λ ws → get h′ i ≡ just (obj a ws)

by-eval : Eval t r h st ok r′ h′ → Ext h h′
by-eval ev {i} g = runtime-preserves-r-type-heap {i = i} g ev

by-append : ∀ h o → Ext h (snoc h o)
by-append h o {i} g = _ , runtime-getObj-app-left o (gget-dom h i g) g

move-at : Ext h h′ → At t h i a k → At t h′ i a k
move-at {i = i} ext (obj u vs , e , p) with ext {i} e
... | ws , f = obj u ws , f , p

move-typed : Ext h h′ → Typed t h k v a → Typed t h′ k v a
move-typed {v = nullV} _ _ = tt
move-typed {h} {h′} {v = ref i} ext p = move-at {h} {h′} {i = i} (λ {j} → ext {j}) p

move-all : ∀ {P Q : X → Y → Set} {xs ys} → (∀ {x y} → P x y → Q x y) → All₂ P xs ys → All₂ Q xs ys
move-all f nil = nil
move-all f (cons p ps) = cons (f p) (move-all f ps)

move-slot : ∀ {d} → Ext h h′ → Slot t h k v d → Slot t h′ k v d
move-slot {v = nullV} _ _ = tt
move-slot {v = ref i} ext (obj u vs , g , p) with ext {i} g
... | ws , e = obj u ws , e , p

move-object : Ext h h′ → ObjectOK t h o → ObjectOK t h′ o
move-object {t = t} {o = obj (rt k _) _} ext (u , fs , cf , eq , ps) =
  u , fs , cf , eq , move-all (λ {v d} → move-slot {t = t} {k = k} {v} {d} ext) ps

move-config : Config t s r h → Ext h h′ → WFHeap t h′ → Config t s r h′
move-config {t} {h = h} {h′} w ext heap with context w
... | i , k , g , p with project-inv RT.qual h i p
...   | obj u vs , e , refl with ext {i} e
...     | ws , e′ = from-values (tableOK w) heap (staticOK w) g
  (project-get {h = h′} {i} RT.qual e′)
  (move-all (λ {v a} → move-typed {t = t} {k = RT.qual u} {v} {a} ext) (values w g p))

r-muttype-app-preserve-old : ∀ {h : Heap} (o : Obj) → InDom h i → mutType (snoc h o) i ≡ mutType h i
r-muttype-app-preserve-old {i} {h} o d with gget-Some d
... | u , e = trans (project-get {h = snoc h o} {i} RT.qual (runtime-getObj-app-left o d e))
  (sym (project-get {h = h} {i} RT.qual e))

r-muttype-app-preserve-old-Some : ∀ {h : Heap} (o : Obj) → InDom h i → mutType (snoc h o) i ≡ just q → mutType h i ≡ just q
r-muttype-app-preserve-old-Some o d = trans (sym (r-muttype-app-preserve-old o d))

r-muttype-update-field-preserve : ∀ h i f v j → mutType (updateField h i f v) j ≡ mutType h j
r-muttype-update-field-preserve h i f v j with get h i in e
... | nothing = refl
... | just o with nat-eq i j
...   | left refl rewrite update-same (obj (typeOf o) (update f v (slots o))) (gget-dom h i e) | e = refl
...   | right n rewrite update-diff h i j (obj (typeOf o) (update f v (slots o))) n = refl

-- A non-null argument cannot be assigned to Lost. Only Bot is
-- below Lost, and Bot has no runtime inhabitant.
ordinary-target : ∀ {p u} → Context q p k → p ⊑ u → Ordinary u
ordinary-target _ (same h) = h
ordinary-target _ read = Qualifiers.o
ordinary-target () bottom

pass-rdm : ∀ k p {q u} → Context q p k → Ordinary (vpa-mutability-qq-abstract-state p rdm) →
  Context u (vpa-mutability-qq-abstract-state p rdm) k → Context u rdm q
pass-rdm k mut mutableV _ r = r
pass-rdm k imm immutableV _ r = r
pass-rdm mutR rdm mutableV _ r = r
pass-rdm immR rdm immutableV _ r = r
pass-rdm k ro _ () _
pass-rdm k lost _ () _
pass-rdm k bot () _ _

pass-abs : ∀ k p l {q u} → Context q p k → Ordinary (vpa-mutability-qq-abstract-state p l) →
  Context u (vpa-mutability-qq-abstract-state p l) k → Context u l q
pass-abs k p rdm = pass-rdm k p
pass-abs k p mut _ _ r = r
pass-abs k p imm _ _ r = r
pass-abs k p ro _ _ r = r
pass-abs k p lost _ _ r = r
pass-abs k p bot _ _ r = r

pass-ro : ∀ k p l {q u} → Context q p k → Ordinary (vpa-mutability-qq-readonly-state p l) →
  Context u (vpa-mutability-qq-readonly-state p l) k → Context u l q
pass-ro k p rdm = pass-rdm k p
pass-ro k mut mut _ _ r = r
pass-ro k imm mut _ () _
pass-ro k ro mut _ () _
pass-ro k lost mut _ () _
pass-ro k bot mut _ () _
pass-ro k rdm mut _ () _
pass-ro k p imm _ _ r = r
pass-ro k p ro _ _ r = r
pass-ro k p lost _ _ r = r
pass-ro k p bot _ _ r = r

pass : ∀ m k a b {q u} → Context q (qual a) k → Ordinary (qual (callView m a b)) →
  Context u (qual (callView m a b)) k → Context u (qual b) q
pass abstractS k a b = pass-abs k (qual a) (qual b)
pass concreteS k a b = pass-abs k (qual a) (qual b)
pass readonlyS k a b = pass-ro k (qual a) (qual b)
pass transitiveS k a b = pass-ro k (qual a) (qual b)

view-base : ∀ m a b → cls (callView m a b) ≡ cls b
view-base abstractS a b = refl
view-base concreteS a b = refl
view-base readonlyS a b = refl
view-base transitiveS a b = refl

pass-value : ∀ m a b → Context q (qual a) k → Typed t h k v sTy →
  Qualified t sTy (callView m a b) → Typed t h q v b
pass-value {v = nullV} _ _ _ _ _ _ = tt
pass-value {k = k} {v = ref i} m a b ctx (o , e , sub , fit) r =
  o , e , chain sub base′ , pass m k a b ctx (ordinary-target {k = k} fit qr) (widen {k = k} qr fit)
  where
    qr = qualified_type_subtype_q_subtype r
    base′ = substBase (view-base m a b) (qualified_type_subtype_base_subtype r)
      where
        substBase : ∀ {t c d e} → d ≡ e → Base t c d → Base t c e
        substBase refl s = s


raw : Field → Ty
raw (fld (ft _ q c) _) = ty (fieldQ q) c

slot-view : ∀ m a d → fieldType m a d ≡ callView m a (raw d)
slot-view abstractS a d = refl
slot-view concreteS a d = refl
slot-view readonlyS a d = refl
slot-view transitiveS a d = refl

heap-fit : ∀ k d → Context q (fieldQ d) k → HeapFits q (vpa-mutability-rec-fld k d)
heap-fit k mutF mutableV = hm
heap-fit k immF immutableV = hi
heap-fit k roF readonlyV = hr
heap-fit mutR rdmF mutableV = hm
heap-fit immR rdmF immutableV = hi

to-slot : ∀ d → Typed t h k v (raw d) → Slot t h k v d
to-slot {v = nullV} d tv = tt
to-slot {k = k} {v = ref i} (fld (ft _ q _) _) (o , e , s , r) = o , e , s , heap-fit k q r

replace-slot : ∀ {d} → WFHeap t h → get h i ≡ just o → FieldLookup t (RT.cls (typeOf o)) f d →
  Slot t h (RT.qual (typeOf o)) v d → ObjectOK t h (obj (typeOf o) (update f v (slots o)))
replace-slot {h = h} {i} {o} {f} {v = v} w g (found coll getF) slot with w {i} g
... | use , fs , cf , eq , ps rewrite collect-fields-deterministic-rel coll cf =
  use , fs , cf , trans (update-length f v (slots o)) eq ,
    Forall2-update ps (gget-dom fs f getF) (λ d h → cast (unique getF h) slot)
  where
    cast : ∀ {d e : Field} {P : Field → Set} → d ≡ e → P d → P e
    cast refl x = x

heap-write : WFHeap t h → Ext h (update i (obj (typeOf o) vs) h) →
  get h i ≡ just o → ObjectOK t h (obj (typeOf o) vs) →
  WFHeap t (update i (obj (typeOf o) vs) h)
heap-write {t} {h} {i} {o} {vs} w ext g newOK {j} {u} e with nat-eq i j
... | left refl rewrite unique e (update-same (obj (typeOf o) vs) (gget-dom h i g)) =
  move-object {o = obj (typeOf o) vs} (λ {x} → ext {x}) newOK
... | right ne = move-object {o = u} (λ {x} → ext {x}) (w {j}
  (trans (sym (update-diff h i j (obj (typeOf o) vs) ne)) e))

updated-heap : WFHeap t h → Ext h (updateField h i f v) → get h i ≡ just o →
  ObjectOK t h (obj (typeOf o) (update f v (slots o))) → WFHeap t (updateField h i f v)
updated-heap {h = h} {i} {f} {v} {o} w ext g newOK rewrite g =
  heap-write {i = i} {o} {vs = update f v (slots o)} w (λ {x} → ext {x}) g newOK

write-ext : ∀ h i f v → Ext h (updateField h i f v)
write-ext h i f v {j} g with get h i in e
... | nothing = _ , g
... | just o with nat-eq i j
...   | left refl with unique e g
...     | refl = _ , update-same (obj (typeOf o) (update f v (slots o))) (gget-dom h i e)
write-ext h i f v {j} g | just o | right n =
  _ , trans (update-diff h i j (obj (typeOf o) (update f v (slots o))) n) g

preservation-fldwrite-ok : Config t s r h → StmtType t s m (write x f y) z →
  Eval t r h (write x f y) ok r h′ → Config t z r h′
preservation-fldwrite-ok {t} {r = r} {h} {m} {x} {f} {y} w (tWrite {a = a} {b} {f = d} _ gx gy _ l _ sub _)
  ev@(writeS {i = i} {o} {v = v} ex e _ _ ey out) with context w
... | j , k , g , p with typed-local {x = x} w g p gx ex | typed-local {x = y} w g p gy ey
...   | u , eq , base′ , fit | tv rewrite unique eq e | slot-view m a d | write-heap out =
  move-config w (write-ext h i f v) (updated-heap {i = i} {f} {v} (heapOK w) (write-ext h i f v) e
    (replace-slot {f = f} {v = v} (heapOK w) e (field-inheritance-subtyping base′ l)
      (to-slot {t = t} {h} {k = RT.qual (typeOf o)} {v} d
        (pass-value {k = k} {v = v} m a (raw d) fit tv sub))))

preservation-fldwrite-ok-abstract-state : Config t s r h → StmtType t s abstractS (write x f y) z →
  Eval t r h (write x f y) ok r h′ → Config t z r h′
preservation-fldwrite-ok-abstract-state = preservation-fldwrite-ok

preservation-fldwrite-ok-readonly-state : Config t s r h → StmtType t s readonlyS (write x f y) z →
  Eval t r h (write x f y) ok r h′ → Config t z r h′
preservation-fldwrite-ok-readonly-state = preservation-fldwrite-ok


snoc-case : ∀ (xs : List X) v {i u} → get (snoc xs v) i ≡ just u → (get xs i ≡ just u) ⊎ (v ≡ u)
snoc-case [] v {zero} refl = right refl
snoc-case (_ ∷ _) v {zero} refl = left refl
snoc-case (_ ∷ xs) v {suc i} p = snoc-case xs v {i} p

heap-append : WFHeap t h → ObjectOK t h o → WFHeap t (snoc h o)
heap-append {t} {h} {o} heap newOK {i} {u} g with snoc-case h o {i} g
... | left e = move-object {o = u} (by-append h o) (heap {i} e)
... | right refl = move-object {o = o} (by-append h o) newOK

created : ∀ k b → Context (vpa-mutability-object-creation k b) (classQ b) k
created k mutC = mutableV
created k immC = immutableV
created mutR rdmC = mutableV
created immR rdmC = immutableV

created-agrees : ∀ k b d → vpa-mutability-bound (classQ b) d ≡ classQ b →
  Agrees (vpa-mutability-object-creation k b) d
created-agrees k mutC mutC _ = fixedM
created-agrees k immC immC _ = fixedI
created-agrees k b rdmC _ = dynamic

init-one : ∀ a f {d} → Agrees k d → At t h i a k → initField t d a f → At t h i (raw f) k
init-one {k} {t} {h} {i} a f {d} g (o , e , s , fit) r =
  o , e , chain s (qualified_type_subtype_base_subtype r) ,
  override-return-qualifier-typable (qual (raw f)) g (forward (sym (adapt-agree (qual a) g)) fit)
    (qualified_type_subtype_q_subtype r)
  where
    forward : ∀ {q p l} → p ≡ l → Fits q p → Fits q l
    forward refl h = h

initialize : ∀ {d fs} → Agrees k d → All₂ (Typed t h k) vs s →
  All₂ (initField t d) s fs → All₂ (Slot t h k) vs fs
initialize g nil nil = nil
initialize g (cons {x = nullV} _ ps) (cons _ ls) = cons tt (initialize g ps ls)
initialize {k} {t} {h} {d = d} g (cons {x = ref i} {y = a} p ps) (cons {y = f} r ls) =
  cons (to-slot {t = t} {h} {k} {v = ref i} f
    (init-one {h = h} {i = i} a f g p r)) (initialize g ps ls)

creation-args : ∀ b → All₂ (Typed t h k) vs s → All₂ (Qualified t) s (map (adapt b) z) →
  All₂ (Typed t h (vpa-mutability-object-creation k b)) vs z
creation-args {z = []} b nil nil = nil
creation-args {k = k} {z = a ∷ z} b (cons {x = v} p ps) (cons r ls) =
  cons (pass-value {k = k} {v = v} abstractS (ty (classQ b) 0) a (created k b) p r) (creation-args b ps ls)

this-ref : ∀ r {i} → get (vars r) 0 ≡ just (ref i) → this (vars r) ≡ just i
this-ref (env (ref _ ∷ _)) refl = refl

preservation-new-ok : ∀ {b} → Config t s r h → StmtType t s m (new x b c xs) z →
  Eval t r h (new x b c xs) ok r′ h′ → Config t z r′ h′
preservation-new-ok {t} {s} {r} {h} {x = x} {c} {xs} {b = b} w
  (tNew {h = ctorSig d ps} _ gx args _ lookup n eq params′ sub)
  (newS {i = i} {vs} {k} getR vals mu)
  with constructor-lookup-wf (tableOK w) (constructor-sig-lookup-dom {t} {c} lookup) lookup
... | bd , _ , fs , coll , _ , rules =
  assign-value {x = x} {v = ref (length h)} (move-config w (by-append h newObj) heap) g
    (trans (r-muttype-app-preserve-old newObj dom) mu) n gx
    (wf-r-typable-subtype {i = length h} heap (newObj , last h newObj , identity cd , created k b) sub)
  where
    g = this-ref r getR
    cd = constructor-sig-lookup-dom {t} {c} lookup
    dom = gget-dom h i (fst (snd (project-inv RT.qual h i mu)))
    newObj = obj (rt (vpa-mutability-object-creation k b) c) vs
    agree = created-agrees k b d eq
    typedArgs = runtime-lookup-list-preserves-typing {xs = xs} g mu w args vals
    slotsOK = initialize agree (creation-args {z = ps} b typedArgs params′) rules
    heap : WFHeap t (snoc h newObj)
    heap = heap-append {o = newObj} (heapOK w)
      ((d , bd , cd , agree) , fs , coll , Forall2-length slotsOK , slotsOK)
