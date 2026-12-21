module DynamicExamples where

open import Bigstep
open import Runtime
open import StaticExamples using (table; witness-class-table-well-formed; rootClass)
open import Qualifiers using () renaming (r to ordinaryRdm)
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

allocation-then-skip-executes : ∀ {b u} → get (vars r) 0 ≡ just (ref i) → runtime-lookup-list r xs ≡ just vs →
  mutType h i ≡ just k → vpa-mutability-object-creation k b ≡ u → o ≡ obj (rt u c) vs →
  h′ ≡ snoc h o → r′ ≡ update-r-env-value r x (ref (length h)) →
  Eval t r h (seq (new x b c xs) skip) ok r′ h′
allocation-then-skip-executes g p s refl refl refl refl = seqS (newS g p s) skipS

field-write-npe-executes : get (vars r) x ≡ just nullV → Eval t r h (write x f y) npe r h
field-write-npe-executes = nullWrite

sequence-propagates-npe : Eval t r h st npe r′ h′ → Eval t r h (seq st st′) npe r′ h′
sequence-propagates-npe e = stopS e nullFail

field-write-mutation-exception-executes : ∀ {z} →
  get (vars r) x ≡ just (ref i) → get h i ≡ just o → get (slots o) f ≡ just w →
  Assignability t (RT.cls (typeOf o)) f z → get (vars r) y ≡ just v →
  runtimeMode (RT.qual (typeOf o)) z ≡ final → Eval t r h (write x f y) mutation r h
field-write-mutation-exception-executes g p s u l eq = writeS g p s u l (deny eq)
  where
    deny : ∀ {h i f v a} → a ≡ final → WriteResult h i f v a mutation h
    deny refl = denied

sequence-propagates-mutation-exception : Eval t r h st mutation r′ h′ → Eval t r h (seq st st′) mutation r′ h′
sequence-propagates-mutation-exception e = stopS e mutationFail

witnessHeap : Heap
witnessHeap = obj (rt mutR 0) [] ∷ []

witness-runtime-configuration-well-formed : Config table (ty rdm 0 ∷ []) (env (ref 0 ∷ [])) witnessHeap
witness-runtime-configuration-well-formed = config witness-class-table-well-formed
  (λ { {zero} refl → (rdmC , refl , first , dynamic) , [] , root {k = rootClass} refl refl , refl , nil
     ; {suc i} () })
  (first , (0 , refl , first) , cons first nil)
  (first , cons (rdmC , refl , same ordinaryRdm , first) nil) refl
  (λ { refl refl {zero} refl → ref 0 , refl , obj (rt mutR 0) [] , refl , identity first , mutableV
     ; refl refl {suc i} () })
