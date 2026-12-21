module Bigstep where

open import Runtime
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
    s : SEnv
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

data Result : Set where
  ok npe mutation : Result

data EvalExpr (t : CT) (r : REnv) (h : Heap) : Expr → Value → Result → REnv → Heap → Set where
  nullE : EvalExpr t r h null nullV ok r h
  varE : ∀ {x v} → get (vars r) x ≡ just v → EvalExpr t r h (variableAt x) v ok r h
  readE : ∀ {x f i o v} → get (vars r) x ≡ just (ref i) → get h i ≡ just o → get (slots o) f ≡ just v →
    EvalExpr t r h (fieldAt x f) v ok r h
  failE : ∀ {x f} → get (vars r) x ≡ just nullV → EvalExpr t r h (fieldAt x f) nullV npe r h

ref-unique : ∀ {u} → u ≡ just (ref i) → u ≡ just (ref j) → i ≡ j
ref-unique refl refl = refl

no-ref : ∀ {u} → u ≡ just nullV → u ≡ just (ref i) → Empty
no-ref refl ()

eval-expr-deterministic : ∀ {p q} → EvalExpr t r h e v p r′ h′ → EvalExpr t r h e w q r″ h″ →
  (v ≡ w) × (p ≡ q) × (r′ ≡ r″) × (h′ ≡ h″)
eval-expr-deterministic nullE nullE = refl , refl , refl , refl
eval-expr-deterministic (varE g) (varE l) = unique g l , refl , refl , refl
eval-expr-deterministic (failE _) (failE _) = refl , refl , refl , refl
eval-expr-deterministic (failE g) (readE l _ _) = elim (no-ref g l)
eval-expr-deterministic (readE l _ _) (failE g) = elim (no-ref g l)
eval-expr-deterministic (readE g a b) (readE l c d) rewrite ref-unique g l | unique a c =
  unique b d , refl , refl , refl

read-slot : ∀ {fs d} → All₂ (Slot t h k) vs fs → get vs f ≡ just v → get fs f ≡ just d → Slot t h k v d
read-slot {f = f} = Forall2-nth-error f

typed-local : Config t s r h → this (vars r) ≡ just i → mutType h i ≡ just k →
  get s x ≡ just a → get (vars r) x ≡ just v → Typed t h k v a
typed-local {x = x} w e p g l with Config.typed w e p {x} g
... | _ , m , h rewrite unique m l = h

-- RDM fields depend on the receiver. A readonly view loses precision.
rdm-read : ∀ k p {q u} → Context q p k → HeapFits u (vpa-mutability-runtime q rdm) →
  Context u (vpa-mutability-qq-abstract-state p rdm) k
rdm-read mutR mut mutableV hm = mutableV
rdm-read mutR imm immutableV hi = immutableV
rdm-read mutR rdm mutableV hm = mutableV
rdm-read mutR ro _ _ = lostV
rdm-read mutR lost _ _ = lostV
rdm-read mutR bot () _
rdm-read immR mut mutableV hm = mutableV
rdm-read immR imm immutableV hi = immutableV
rdm-read immR rdm immutableV hi = immutableV
rdm-read immR ro _ _ = lostV
rdm-read immR lost _ _ = lostV
rdm-read immR bot () _

slot-qual : ∀ m k p d {q u} → Context q p k → HeapFits u (vpa-mutability-rec-fld q d) →
  Context u (qual (fieldType m (ty p 0) (fld (ft final d 0) 0))) k
slot-qual abstractS k p rdmF r w = rdm-read k p r w
slot-qual concreteS k p rdmF r w = rdm-read k p r w
slot-qual readonlyS k p rdmF r w = rdm-read k p r w
slot-qual transitiveS k p rdmF r w = rdm-read k p r w
slot-qual abstractS k p roF _ hr = readonlyV
slot-qual abstractS k p immF _ hi = immutableV
slot-qual concreteS k p roF _ hr = readonlyV
slot-qual concreteS k p immF _ hi = immutableV
slot-qual readonlyS k p roF _ hr = readonlyV
slot-qual readonlyS k p immF _ hi = immutableV
slot-qual transitiveS k p roF _ hr = readonlyV
slot-qual transitiveS k p immF _ hi = immutableV
slot-qual abstractS k p mutF _ hm = mutableV
slot-qual concreteS k p mutF _ hm = mutableV
slot-qual readonlyS k mut mutF _ hm = mutableV
slot-qual readonlyS k imm mutF _ hm = lostV
slot-qual readonlyS k rdm mutF _ hm = lostV
slot-qual readonlyS k ro mutF _ hm = lostV
slot-qual readonlyS k lost mutF _ hm = lostV
slot-qual readonlyS k bot mutF _ hm = lostV
slot-qual transitiveS k mut mutF _ hm = mutableV
slot-qual transitiveS k imm mutF _ hm = lostV
slot-qual transitiveS k rdm mutF _ hm = lostV
slot-qual transitiveS k ro mutF _ hm = lostV
slot-qual transitiveS k lost mutF _ hm = lostV
slot-qual transitiveS k bot mutF _ hm = lostV

read-value : ∀ m k a d → Context q (qual a) k → Slot t h q v d → Typed t h k v (fieldType m a d)
read-value {v = nullV} m k a d r _ = tt
read-value {q = q} {t = t} {v = ref i} m k (ty p c) (fld (ft z u b) x) r (o , e , sub , ok′) =
  o , e , baseOK m sub , fit m (slot-qual m k p u {q} r ok′)
  where
    baseOK : ∀ m → Base t (RT.cls (typeOf o)) b → Base t (RT.cls (typeOf o)) (cls (fieldType m (ty p c) (fld (ft z u b) x)))
    baseOK abstractS s = s
    baseOK concreteS s = s
    baseOK readonlyS s = s
    baseOK transitiveS s = s
    fit : ∀ m → Context (RT.qual (typeOf o)) (qual (fieldType m (ty p 0) (fld (ft final u 0) 0))) k →
      Context (RT.qual (typeOf o)) (qual (fieldType m (ty p c) (fld (ft z u b) x))) k
    fit abstractS s = s
    fit concreteS s = s
    fit readonlyS s = s
    fit transitiveS s = s

expr-eval-preservation : this (vars r) ≡ just i → mutType h i ≡ just k → Config t s r h →
  ExprType t s m e a → EvalExpr t r h e v ok r′ h′ → Typed t h k v a
expr-eval-preservation g p w (eNull _ _) nullE = tt
expr-eval-preservation g p w (eVar {x} _ e) (varE l) = typed-local {x = x} w g p e l
expr-eval-preservation {k = k} {m = m} g p w (eField {x} {a} {f} {d} _ e lookup) (readE {i = j} l oget slot)
  with typed-local {x = x} w g p e l
... | o , u , sub , fits with unique oget u
...   | refl with Config.heapOK w {j} u | field-inheritance-subtyping sub lookup
...     | _ , fs , coll , _ , all | found other df rewrite collect-fields-deterministic-rel other coll =
  read-value m k a d fits (read-slot {f = f} all slot df)


runtimeMode : QR → A → A
runtimeMode _ assignable = assignable
runtimeMode mutR rda = assignable
runtimeMode _ _ = final

data Failed : Result → Set where
  nullFail : Failed npe
  mutationFail : Failed mutation

data Return (r : REnv) (x : Var) (u : Method) (out : REnv) : Result → REnv → Set where
  success : ∀ {v} → get (vars out) (result (body u)) ≡ just v → Return r x u out ok (update-r-env-value r x v)
  failure : ∀ {p} → Failed p → Return r x u out p out

data WriteResult (h : Heap) (i f : Nat) (v : Value) : A → Result → Heap → Set where
  changed : WriteResult h i f v assignable ok (updateField h i f v)
  denied : WriteResult h i f v final mutation h

allocate : Heap → QR → QC → Nat → List Value → Heap
allocate h k b c vs = snoc h (obj (rt (vpa-mutability-object-creation k b) c) vs)

data Eval (t : CT) (r : REnv) (h : Heap) : Stmt → Result → REnv → Heap → Set where
  skipS : Eval t r h skip ok r h
  localS : ∀ {x a} → get (vars r) x ≡ nothing → Eval t r h (local a x) ok (env (snoc (vars r) nullV)) h
  assignS : ∀ {x e w v} → get (vars r) x ≡ just w → EvalExpr t r h e v ok r h →
    Eval t r h (assign x e) ok (update-r-env-value r x v) h
  failS : ∀ {x e w v} → get (vars r) x ≡ just w → EvalExpr t r h e v npe r h →
    Eval t r h (assign x e) npe r h
  writeS : ∀ {x f y i o a w v p h′} → get (vars r) x ≡ just (ref i) → get h i ≡ just o →
    get (slots o) f ≡ just w → Assignability t (RT.cls (typeOf o)) f a → get (vars r) y ≡ just v →
    WriteResult h i f v (runtimeMode (RT.qual (typeOf o)) a) p h′ → Eval t r h (write x f y) p r h′
  nullWrite : ∀ {x f y} → get (vars r) x ≡ just nullV → Eval t r h (write x f y) npe r h
  newS : ∀ {x b c xs i vs k} → get (vars r) 0 ≡ just (ref i) → runtime-lookup-list r xs ≡ just vs →
    mutType h i ≡ just k → Eval t r h (new x b c xs) ok (update-r-env-value r x (ref (length h))) (allocate h k b c vs)
  callS : ∀ {x n y xs i c u vs out h′ p r′} → get (vars r) y ≡ just (ref i) →
    baseType h i ≡ just c → Find t c n u → runtime-lookup-list r xs ≡ just vs →
    Eval t (env (ref i ∷ vs)) h (code (body u)) p out h′ → Return r x u out p r′ →
    Eval t r h (call x n y xs) p r′ h′
  nullCall : ∀ {x n y xs} → get (vars r) y ≡ just nullV → Eval t r h (call x n y xs) npe r h
  seqS : ∀ {a b mid h₁ p out h₂} → Eval t r h a ok mid h₁ → Eval t mid h₁ b p out h₂ → Eval t r h (seq a b) p out h₂
  stopS : ∀ {a b p out h′} → Eval t r h a p out h′ → Failed p → Eval t r h (seq a b) p out h′

return-unique : ∀ {u out p} → Return r x u out p r′ → Return r x u out p r″ → r′ ≡ r″
return-unique (success g) (success l) rewrite unique g l = refl
return-unique (failure _) (failure _) = refl
return-unique (success _) (failure ())
return-unique (failure ()) (success _)

write-unique : ∀ {a p q} → WriteResult h i f v a p h′ → WriteResult h i f v a q h″ → (p ≡ q) × (h′ ≡ h″)
write-unique changed changed = refl , refl
write-unique denied denied = refl , refl

eval-stmt-deterministic : ∀ {p q} → Eval t r h st p r′ h′ → Eval t r h st q r″ h″ →
  (p ≡ q) × (r′ ≡ r″) × (h′ ≡ h″)
eval-stmt-deterministic skipS skipS = refl , refl , refl
eval-stmt-deterministic (localS _) (localS _) = refl , refl , refl
eval-stmt-deterministic (assignS _ a) (assignS _ b) rewrite fst (eval-expr-deterministic a b) = refl , refl , refl
eval-stmt-deterministic (assignS _ a) (failS _ b) with eval-expr-deterministic a b
... | _ , () , _
eval-stmt-deterministic (failS _ a) (assignS _ b) with eval-expr-deterministic a b
... | _ , () , _
eval-stmt-deterministic (failS _ _) (failS _ _) = refl , refl , refl
eval-stmt-deterministic (nullWrite _) (nullWrite _) = refl , refl , refl
eval-stmt-deterministic (nullWrite a) (writeS b _ _ _ _ _) = elim (no-ref a b)
eval-stmt-deterministic (writeS b _ _ _ _ _) (nullWrite a) = elim (no-ref a b)
eval-stmt-deterministic (writeS a b _ d e u) (writeS g l _ m n w)
  rewrite ref-unique a g | unique b l | sf-assignability-deterministic-rel d m | unique e n =
  fst (write-unique u w) , refl , snd (write-unique u w)
eval-stmt-deterministic (newS a b c) (newS g l m) rewrite ref-unique a g | unique b l | unique c m = refl , refl , refl
eval-stmt-deterministic (nullCall _) (nullCall _) = refl , refl , refl
eval-stmt-deterministic (nullCall a) (callS b _ _ _ _ _) = elim (no-ref a b)
eval-stmt-deterministic (callS b _ _ _ _ _) (nullCall a) = elim (no-ref a b)
eval-stmt-deterministic (callS a b c d e f) (callS g l m n p q)
  rewrite ref-unique a g | unique b l | find-method-with-name-deterministic c m | unique d n
  with eval-stmt-deterministic e p
... | refl , refl , refl = refl , return-unique f q , refl
eval-stmt-deterministic (seqS a b) (seqS c d) with eval-stmt-deterministic a c
... | refl , refl , refl = eval-stmt-deterministic b d
eval-stmt-deterministic (seqS a _) (stopS b x) with eval-stmt-deterministic a b | x
... | refl , _ | ()
eval-stmt-deterministic (stopS a x) (seqS b _) with eval-stmt-deterministic a b | x
... | refl , _ | ()
eval-stmt-deterministic (stopS a _) (stopS b _) = eval-stmt-deterministic a b

write-keeps-type : ∀ {u} → get h i ≡ just (obj u vs) → get h j ≡ just o →
  Σ (List Value) λ ws → get (updateField h j f v) i ≡ just (obj u ws)
write-keeps-type {h} {i} {vs} {j} {o} {f} {v} g l rewrite l with nat-eq j i
... | left refl with unique l g
...   | refl = update f v vs , runtime-getObj-update-same _ (gget-dom h i g)
write-keeps-type {h} {i} {vs} {j} {o} {f} {v} g l | right ne =
  vs , trans (runtime-getObj-update-diff h j i (obj (typeOf o) (update f v (slots o))) ne) g

write-heap : ∀ {a} → WriteResult h i f v a ok h′ → h′ ≡ updateField h i f v
write-heap changed = refl

runtime-preserves-r-type-heap : ∀ {u} → get h i ≡ just (obj u vs) → Eval t r h st ok r′ h′ →
  Σ (List Value) λ ws → get h′ i ≡ just (obj u ws)
runtime-preserves-r-type-heap g skipS = _ , g
runtime-preserves-r-type-heap g (localS _) = _ , g
runtime-preserves-r-type-heap g (assignS _ _) = _ , g
runtime-preserves-r-type-heap {h = h} {i = i} g (writeS {f = f} {i = j} {v = v} _ l _ _ _ w) rewrite write-heap w =
  write-keeps-type {h} {i = i} {j = j} {f = f} {v = v} g l
runtime-preserves-r-type-heap {h} {i} g (newS {b = b} {c} {vs = vs} {k} _ _ _) =
  _ , trans (old (obj (rt (vpa-mutability-object-creation k b) c) vs) (gget-dom h i g)) g
runtime-preserves-r-type-heap {i = i} g (callS _ _ _ _ ev _) = runtime-preserves-r-type-heap {i = i} g ev
runtime-preserves-r-type-heap {i = i} g (seqS a b) with runtime-preserves-r-type-heap {i = i} g a
... | _ , e = runtime-preserves-r-type-heap {i = i} e b
runtime-preserves-r-type-heap g (stopS _ ())
