module Preservation where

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

pass-list : ∀ m a → Context q (qual a) k → All₂ (Typed t h k) vs s →
  All₂ (λ p b → Qualified t p (callView m a b)) s z → All₂ (Typed t h q) vs z
pass-list m a r nil nil = nil
pass-list {k = k} m a r (cons {x = v} p ps) (cons {y = b} h hs) =
  cons (pass-value {k = k} {v = v} m a b r p h) (pass-list m a r ps hs)

self-rdm : ∀ q → Context q rdm q
self-rdm mutR = mutableV
self-rdm immR = immutableV

pass-self : ∀ m a b → mutType h i ≡ just q → At t h i a k → Receiver t m a b → At t h i b q
pass-self {h} {i} {k = k} m a b g r@(o , e , _ , ctx) (left p) rewrite unique g (project-get {h = h} {i} RT.qual e) =
  pass-value {k = k} {h = h} {v = ref i} m a b ctx r p
pass-self {h} {i} m a (ty .rdm c) g (o , e , s , _) (right (_ , refl , sub))
  rewrite unique g (project-get {h = h} {i} RT.qual e) = o , e , chain s sub , self-rdm _

static-frame : ∀ m → Config t s r h → get (vars r) y ≡ just (ref i) → baseType h i ≡ just c →
  Find t (cls a) n u → get s y ≡ just a → static-getType-list s xs ≡ just argsT → get s 0 ≡ just b →
  runtime-lookup-list r xs ≡ just vs → Receiver t m a (recv (sig u)) →
  All₂ (λ p b → Qualified t p (callView m a b)) argsT (params (sig u)) → Frame t h i vs (sig u)
static-frame {r = r} {h} {y} {i} {a = a} {u = u} {xs} m w v base′ find g es _ vals rcv args with context w
... | j , k , e , p with typed-local {x = y} w e p g v
...   | o , l , sub , fit =
  let d = snd (base_subtype_domain sub)
      ct = tableOK w
      wf = first , cons (method-sig-wf-receiver-by-find ct d find) (method-sig-wf-parameters-by-find ct d find)
      mu = project-get {h = h} {i} RT.qual l
  in from-values ct (heapOK w) wf refl mu
       (cons (pass-self {h} {i} {k = k} m a (recv (sig u)) mu (o , l , sub , fit) rcv)
         (pass-list m a fit (runtime-lookup-list-preserves-typing {xs = xs} e p w es vals) args))

callee-frame-wf-rs-ts : Config t s r h → get (vars r) y ≡ just (ref i) → baseType h i ≡ just c →
  Find t (cls a) n u → get s y ≡ just a → static-getType-list s xs ≡ just argsT → get s 0 ≡ just b →
  runtime-lookup-list r xs ≡ just vs → Receiver t readonlyS a (recv (sig u)) →
  All₂ (λ p b → Qualified t p (callView readonlyS a b)) argsT (params (sig u)) → Frame t h i vs (sig u)
callee-frame-wf-rs-ts {y = y} {xs = xs} = static-frame {y = y} {xs = xs} readonlyS

callee-frame-wf-abs : Config t s r h → get (vars r) y ≡ just (ref i) → baseType h i ≡ just c →
  Find t (cls a) n u → get s y ≡ just a → static-getType-list s xs ≡ just argsT → get s 0 ≡ just b →
  runtime-lookup-list r xs ≡ just vs → Receiver t abstractS a (recv (sig u)) →
  All₂ (λ p b → Qualified t p (callView abstractS a b)) argsT (params (sig u)) → Frame t h i vs (sig u)
callee-frame-wf-abs {y = y} {xs = xs} = static-frame {y = y} {xs = xs} abstractS

declaring : Base t c d → WFMethod t d u → Base t c (cls (recv (sig u)))
declaring sub w rewrite receiverOK w = sub

Body : CT → Method → SEnv → Set
Body t u = StmtType t (frame (sig u)) (scope (sig u)) (code (body u))

typed-call-target : Config t s r h → StmtType t s m (call x n y xs) z →
  get (vars r) y ≡ just (ref i) → baseType h i ≡ just c → Find t c n u → runtime-lookup-list r xs ≡ just vs →
  Σ Nat λ d → Σ Class λ l → Σ SEnv λ out → Base t c d × (get t d ≡ just l) × Member u (own l) ×
    WFMethod t d u × Body t u out × Frame t h i vs (sig u)
typed-call-target {m = m} {y = y} {xs} {i = i} w
  (tCall _ _ gy es self′ find _ _ rec′ args _) v b lookup vals
  with method-lookup-in-wellformed-inherited (tableOK w) (r-basetype-in-dom {i = i} (heapOK w) b) lookup
... | d , l , sub , g , mem , wf =
  d , l , output wf , sub , g , mem , wf , codeOK wf ,
    refinement-preserves-callee-frame (runtime-call-signature-refines {x = y} {i = i} w gy v b lookup find)
      (static-frame {y = y} {xs = xs} m w v b find gy es self′ vals rec′ args) b (declaring sub wf)

typed-call-has-wf-callee-frame : Config t s r h → StmtType t s m (call x n y xs) z →
  get (vars r) y ≡ just (ref i) → baseType h i ≡ just c → Find t c n u → runtime-lookup-list r xs ≡ just vs →
  Σ SEnv λ out → Body t u out × Frame t h i vs (sig u)
typed-call-has-wf-callee-frame w typ v b lookup vals with typed-call-target w typ v b lookup vals
... | _ , _ , out , _ , _ , _ , _ , p = out , p

safe-scope : ∀ {m n} → Readonly m → Allowed m n → Readonly n
safe-scope h (roCall _ r _) = r

typed-safe-call-runtime-no-mutable-roots : Config t s r h → StmtType t s m (call x n y xs) z → Readonly m →
  get (vars r) y ≡ just (ref i) → baseType h i ≡ just c → Find t c n u → SafeRoots (sig u)
typed-safe-call-runtime-no-mutable-roots {y = y} {i = i} w (tCall _ _ gy _ _ find _ _ _ _ allow) safe v b lookup
  with selected (tableOK w) (r-basetype-in-dom {i = i} (heapOK w) b) lookup
... | _ , _ , wf = rootsOK wf (cast (runtime-call-scope-eq {x = y} {i = i} w gy v b lookup find) (safe-scope safe allow))
  where
    cast : ∀ {m n} → m ≡ n → Readonly n → Readonly m
    cast refl p = p





call-result : ∀ m → WFTable t → WFHeap t h → baseType h i ≡ just c → mutType h i ≡ just q →
  At t h i a k → Refines t (sig u) (sig l) → Base t c (cls (recv (sig u))) →
  Typed t h q v (ret (sig u)) → Qualified t (callView m a (ret (sig l))) b → Typed t h k v b
call-result {v = nullV} m _ _ _ _ _ _ _ _ _ = tt
call-result {i = i} {v = ref j} abstractS = refinement-preserves-call-result-abstract {i = i} {j = j}
call-result {i = i} {v = ref j} concreteS = refinement-preserves-call-result-abstract {i = i} {j = j}
call-result {i = i} {v = ref j} readonlyS = refinement-preserves-call-result-readonly {i = i} {j = j}
call-result {i = i} {v = ref j} transitiveS = refinement-preserves-call-result-readonly {i = i} {j = j}

resume : Config t s r h → StmtType t s m (call x n y xs) z →
  get (vars r) y ≡ just (ref i) → baseType h i ≡ just c → Find t c n u →
  Base t c d → (wf : WFMethod t d u) →
  Eval t (env (ref i ∷ vs)) h (code (body u)) ok r′ h′ →
  Config t (output wf) r′ h′ → get (vars r′) (result (body u)) ≡ just v →
  Config t z (update-r-env-value r x v) h′
resume {t} {r = r} {h} {m} {x} {y = y} {i = i} {u = u} {h′ = h′} {v = v}
  w (tCall {b = a} {u = l} _ gx gy _ _ find n′ resultSub _ _ _) g base′ lookup sub wf ev post readRet
  with move-config w (by-eval ev) (heapOK post)
... | oldW with context oldW | project-inv RT.cls h i base′
...   | j , k , g′ , p | o , e , _ with receiver-mutability-exists-from-bound (gget-dom h i e)
...     | q , mu =
  let dom = gget-dom h i e
      runtime = eval-stmt-preserves-r-muttype ev mu dom
      baseNew = trans (sym (project-stable RT.cls ev dom)) base′
      receiver′ = typed-local {x = y} oldW g′ p gy g
      bodyThis = eval-stmt-preserves-receiver-addr-typed (codeOK wf) ev refl
      bodyValue = typed-local {x = result (body u)} post bodyThis runtime (readOK wf) readRet
      retVal = typed-sub {k = q} {v = v} (heapOK post) bodyValue (returnOK wf)
      refines = runtime-call-signature-refines {x = y} {i = i} w gy g base′ lookup find
  in assign-value {x = x} {v = v} oldW g′ p n′ gx
    (call-result {i = i} {a = a} {k} {u = u} {l} {v} m (tableOK w) (heapOK post)
      baseNew runtime receiver′ refines (declaring sub wf) retVal resultSub)

preservation-pico : Config t s r h → StmtType t s m st z → Eval t r h st ok r′ h′ → Config t z r′ h′
preservation-pico w typ skipS = preservation-skip typ w
preservation-pico w typ ev@(localS _) = preservation-local-ok w typ ev
preservation-pico w typ ev@(assignS _ _) = preservation-varass-ok w typ ev
preservation-pico w typ ev@(writeS _ _ _ _ _ _) = preservation-fldwrite-ok w typ ev
preservation-pico w typ ev@(newS _ _ _) = preservation-new-ok w typ ev
preservation-pico w typ (callS g base′ lookup vals ev (success readRet))
  with typed-call-target w typ g base′ lookup vals
... | d , l , out , sub , _ , _ , wf , _ , frameOK =
  resume w typ g base′ lookup sub wf ev (preservation-pico frameOK (codeOK wf) ev) readRet
preservation-pico w typ (callS _ _ _ _ _ (failure ()))
preservation-pico w (tSeq _ a b) (seqS p q) = preservation-pico (preservation-pico w a p) b q
preservation-pico w typ (stopS _ ())

allowed-mode : ∀ m p a → mode m p a ≡ assignable → vpa-assignability p a ≡ assignable
allowed-mode abstractS p a e = e
allowed-mode concreteS p a e = concrete_assignable_implies_assignable p a e
allowed-mode readonlyS p a e = e
allowed-mode transitiveS p a e = concrete_assignable_implies_assignable p a e

runtime-write : ∀ p a k → Context q p k → vpa-assignability p a ≡ assignable → runtimeMode q a ≡ assignable
runtime-write p assignable k fit eq = refl
runtime-write mut rda k mutableV refl = refl
runtime-write mut final k _ ()
runtime-write imm final k _ ()
runtime-write ro final k _ ()
runtime-write lost final k _ ()
runtime-write bot final k _ ()
runtime-write rdm final k _ ()

forbidden : ∀ {a} → WriteResult h i f v a mutation h′ → a ≡ assignable → Empty
forbidden denied ()

write-safe : Config t s r h → StmtType t s m (write x f y) z →
  Eval t r h (write x f y) mutation r′ h′ → Empty
write-safe {m = m} {x} w (tWrite {a = a} {m = mode′} _ gx _ _ _ lookup _ allowed)
  (writeS {i = i} g e _ slot _ out) with context w
... | j , k , p , l with typed-local {x = x} w p l gx g
...   | o , obj′ , sub , fit rewrite unique e obj′ | sf-assignability-consistent-subtype (tableOK w) sub slot lookup =
  forbidden out (runtime-write (qual a) mode′ k fit (allowed-mode m (qual a) mode′ allowed))

well-typed-field-write-no-mutation-exp : Config t s r h → StmtType t s m (write x f y) z →
  Eval t r h (write x f y) mutation r h → Empty
well-typed-field-write-no-mutation-exp = write-safe

well-typed-no-mutation-exp : Config t s r h → StmtType t s m st z → Eval t r h st mutation r′ h′ → Empty
well-typed-no-mutation-exp w typ ev@(writeS _ _ _ _ _ _) = write-safe w typ ev
well-typed-no-mutation-exp w typ (callS g b lookup vals ev _) with typed-call-has-wf-callee-frame w typ g b lookup vals
... | _ , code′ , wf = well-typed-no-mutation-exp wf code′ ev
well-typed-no-mutation-exp w (tSeq _ a b) (seqS p q) =
  well-typed-no-mutation-exp (preservation-pico w a p) b q
well-typed-no-mutation-exp w (tSeq _ a _) (stopS e _) = well-typed-no-mutation-exp w a e
