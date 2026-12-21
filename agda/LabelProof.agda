module LabelProof where

open import LabelCall
open import LabelHeap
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

old-dom : Ext h h′ → InDom h i → InDom h′ i
old-dom {h′ = h′} {i} ext d with gget-Some d
... | obj u vs , g = gget-dom h′ i (snd (ext {i} g))

compose-guards : ∀ (L M : Paint P) → Keeps L h M → Guards L t m h h′ → Guards M t m h′ h″ →
  Guards L t m h h″
compose-guards {h = h} L M keep g u {i} {f = f} no e guard with g {i} {f = f} no e guard
... | _ , p , eq with u {i} {f = f} (λ bad → no (trans (sym (keep (gget-dom h i e))) bad)) p guard
...   | ws , q , eq′ = ws , q , trans eq eq′

lift-guards : ∀ {n} (L : Paint P) i → ScopeSub n m → Guards (lifted L i) t n h h′ → Guards L t m h h′
lift-guards L i sub g {j} {f = f} _ e guard = g {j} {f = f} (λ ()) e (guard-sub sub guard)

narrow-mark : (L : Paint P) → Mark L v a → Qualified t a b → Mark L v b
narrow-mark {v = nullV} L _ _ = tt
narrow-mark {P} {v = ref i} L h p = tag-sub P (at L i) h (qualified_type_subtype_q_subtype p)

preserve-labels : Eval t r h st ok r′ h′ → ∀ {P} (L : Paint P) → Config t s r h → Graph L t h →
  Vars L s r → Ctx P r h → Readonly m → StmtType t s m st z → Outcome L t m h z r′ h′
preserve-labels {h = h} skipS L w g var ctx safe (tSkip _) =
  outcome L (λ _ → refl) g var (same-guards {h = h} L)
preserve-labels {h = h} (localS {a = a} _) L w g var ctx safe (tLocal _ _ _ _) =
  outcome L (λ _ → refl) g (env-local L w var a) (same-guards {h = h} L)
preserve-labels {r = r} {h = h} {s = s} (assignS {x} {v = v} _ ev) L w g var ctx safe (tAssign _ et _ _ gx sub) =
  outcome L (λ _ → refl) g
    (λ {j} → env-update {s = s} {r} {x} {v = v} L var gx
      (narrow-mark {v = v} L (expr-mark L w g var safe et ev) sub) {j}) (same-guards {h = h} L)
preserve-labels ev@(writeS _ _ _ _ _ _) L w g var ctx safe typ = write-labels L w g var safe typ ev
preserve-labels ev@(newS _ _ _) L w g var ctx safe typ = new-labels L w g var ctx typ ev
preserve-labels {t} {h = h} {h′ = h′} {m = m} (seqS {h₁ = mid} p q) {P} L w g var ctx safe (tSeq _ a b) =
  let first′ = preserve-labels p L w g var ctx safe a
      next′ = preserve-labels q (post first′) (preservation-pico w a p) (graphOK first′) (varsOK first′)
        (ctx-after P w ctx a p) safe b
  in outcome (post next′)
    (λ {i} d → trans (keeps next′ (old-dom {h} {mid} (by-eval p) d)) (keeps first′ d))
    (graphOK next′) (varsOK next′)
    (compose-guards {h = h} {t} {m} {mid} {h′} L (post first′) (keeps first′) (guards first′) (guards next′))
preserve-labels (stopS _ ()) L w g var ctx safe typ
preserve-labels {t} {r} {h} {h′ = h′} {m = m} (callS {i = i} {u = u} {vs} {out} v b lookup vals ev (success {v = val} ret′))
  {P} L w g var ctx safe typ with typed-call-target w typ v b lookup vals
... | _ , _ , _ , _ , _ , _ , wf , _ , cfg =
  let sub = dynamic-scope w typ v b lookup
      body′ = preserve-labels ev (lifted L i) cfg (lift-graph i g)
        (λ {x} → enter-env L w g var safe typ v b lookup vals {x})
        (call-ctx L i vs g) (readonly_state_submethod safe sub) (codeOK wf)
      marked = marked-result {r = out} {v = val} (post body′) wf (varsOK body′) ret′
  in outcome (lowered L i (post body′)) (lower-keeps L i (post body′) (keeps body′))
    (lower-graph L i (post body′) (graphOK body′))
    (λ {x} → call-env L i (post body′) val w g var safe typ v b lookup (keeps body′) marked {x})
    (lift-guards {t = t} {h = h} {h′} L i sub (guards body′))
preserve-labels (callS _ _ _ _ _ (failure ())) L w g var ctx safe typ
