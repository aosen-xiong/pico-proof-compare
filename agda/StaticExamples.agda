module StaticExamples where

open import Syntax
open import Subtyping
open import Helpers
open import ViewpointAdaptation
open import Lookup
open import Typing
open import Qualifiers using (m; i; r; o)
open Compatible

example : CT
example = classDef (classSig rdmC 0 nothing)
  (classBody [] (ctor (ctorSig rdmC (ty rdm 0 ∷ []))) []) ∷ []

inputs : Q → SEnv
inputs q = ty rdm 0 ∷ ty q 0 ∷ ty ro 0 ∷ []

creation : (k : QC) → Ordinary (classQ k) → vpa-mutability-bound (classQ k) rdmC ≡ classQ k →
  adapt k (ty rdm 0) ≡ ty (classQ k) 0 →
  StmtType example (inputs (classQ k)) readonlyS (new 2 k 0 (1 ∷ [])) (inputs (classQ k))
creation k h eq arg = tNew {a = ty ro 0} {as = ty (classQ k) 0 ∷ []} {r = ty rdm 0}
  {h = ctorSig rdmC (ty rdm 0 ∷ [])}
  (first , cons (rdmC , refl , same r , first)
    (cons (rdmC , refl , ok , first) (cons (rdmC , refl , read , first) nil)))
  refl refl refl refl (λ ()) eq (cons subArg nil) (direct first first read (identity first))
  where
    ok : vpa-mutability-bound (classQ k) rdmC ⊑ classQ k
    ok rewrite eq = same h
    subArg : Qualified example (ty (classQ k) 0) (adapt k (ty rdm 0))
    subArg rewrite arg = reflexive first h

object-creation-rdm-constructor-rdm-instantiation :
  StmtType example (inputs rdm) readonlyS (new 2 rdmC 0 (1 ∷ [])) (inputs rdm)
object-creation-rdm-constructor-rdm-instantiation = creation rdmC r refl refl

object-creation-rdm-constructor-imm-instantiation :
  StmtType example (inputs imm) readonlyS (new 2 immC 0 (1 ∷ [])) (inputs imm)
object-creation-rdm-constructor-imm-instantiation = creation immC i refl refl

object-creation-rdm-constructor-mut-instantiation :
  StmtType example (inputs mut) readonlyS (new 2 mutC 0 (1 ∷ [])) (inputs mut)
object-creation-rdm-constructor-mut-instantiation = creation mutC m refl refl

init : Ctor
init = ctor (ctorSig rdmC [])

rootClass : Class
rootClass = classDef (classSig rdmC 0 nothing) (classBody [] init [])

table : CT
table = rootClass ∷ []

witness-class-table-well-formed : WFTable table
witness-class-table-well-formed = wellTable
  (cons (object refl refl refl refl (refl , refl , refl , refl , root {k = rootClass} refl refl) nil empty) nil)
  (rootClass , refl , refl) (λ { {suc n} _ () }) (λ { {zero} refl → refl ; {suc n} () })

readonly-field-with-mutable-bound-is-well-formed :
  WFField (rootClass ∷ classDef (classSig mutC 1 (just 0)) (classBody [] init []) ∷ []) (fld (ft final roF 1) 0)
readonly-field-with-mutable-bound-is-well-formed = mutC , refl , read , next first

touch : Q → MethodSig
touch q = methodSig abstractS (ty ro 0) 0 (ty q 0) []

mutable-bound-allows-mutable-receiver-override : Compatible table mutC (touch mut) (touch rdm)
mutable-bound-allows-mutable-receiver-override = compatible refl refl (reflexive first o) nil (same m)

rdm-bound-rejects-mutable-receiver-override : Compatible table rdmC (touch mut) (touch rdm) → Empty
rdm-bound-rejects-mutable-receiver-override h with receiver h
... | ()

behavioral-return-and-parameter-variance : Compatible table mutC
  (methodSig abstractS (ty imm 0) 1 (ty mut 0) (ty ro 0 ∷ []))
  (methodSig abstractS (ty ro 0) 1 (ty rdm 0) (ty imm 0 ∷ []))
behavioral-return-and-parameter-variance = compatible refl refl (direct first first read (identity first))
  (cons (direct first first read (identity first)) nil) (same m)

mutable-bound-allows-mutable-return-through-rdm-contract : Compatible table mutC
  (methodSig readonlyS (ty mut 0) 2 (ty ro 0) [])
  (methodSig readonlyS (ty rdm 0) 2 (ty rdm 0) [])
mutable-bound-allows-mutable-return-through-rdm-contract = compatible refl refl (reflexive first m) nil read

immClass : Class
immClass = classDef (classSig immC 1 (just 0))
  (classBody (fld (ft rda rdmF 0) 0 ∷ []) (ctor (ctorSig immC (ty rdm 0 ∷ []))) [])

rdm-constructor-parameter-is-adapted-with-immutable-field :
  WFCtor (rootClass ∷ immClass ∷ []) 1 (ctorSig immC (ty rdm 0 ∷ []))
rdm-constructor-parameter-is-adapted-with-immutable-field = refl , cons (rdmC , refl , same r , first) nil ,
  fields immClass , inherit {k = immClass} {d = 0} refl refl (root {k = rootClass} refl refl) ,
  refl , cons (reflexive first i) nil
