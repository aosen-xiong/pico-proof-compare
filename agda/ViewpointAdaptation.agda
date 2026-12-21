module ViewpointAdaptation where

open import Syntax

fieldQ : QF → Q
fieldQ mutF = mut
fieldQ immF = imm
fieldQ roF = ro
fieldQ rdmF = rdm

classQ : QC → Q
classQ mutC = mut
classQ immC = imm
classQ rdmC = rdm

vpa-mutability-qq-abstract-state : Q → Q → Q
vpa-mutability-qq-abstract-state _ mut = mut
vpa-mutability-qq-abstract-state _ imm = imm
vpa-mutability-qq-abstract-state _ ro = ro
vpa-mutability-qq-abstract-state _ lost = lost
vpa-mutability-qq-abstract-state _ bot = bot
vpa-mutability-qq-abstract-state ro rdm = lost
vpa-mutability-qq-abstract-state x rdm = x

vpa-mutability-qq-readonly-state : Q → Q → Q
vpa-mutability-qq-readonly-state _ imm = imm
vpa-mutability-qq-readonly-state _ ro = ro
vpa-mutability-qq-readonly-state _ lost = lost
vpa-mutability-qq-readonly-state _ bot = bot
vpa-mutability-qq-readonly-state mut mut = mut
vpa-mutability-qq-readonly-state _ mut = lost
vpa-mutability-qq-readonly-state x y = vpa-mutability-qq-abstract-state x y

vpa-mutability-tt-abstract-state vpa-mutability-tt-readonly-state : Ty → Ty → Ty
vpa-mutability-tt-abstract-state (ty x _) (ty y c) = ty (vpa-mutability-qq-abstract-state x y) c
vpa-mutability-tt-readonly-state (ty x _) (ty y c) = ty (vpa-mutability-qq-readonly-state x y) c

vpa-mutability-stype-fld-abstract-state vpa-mutability-stype-fld-readonly-state : Q → QF → Q
vpa-mutability-stype-fld-abstract-state x y = vpa-mutability-qq-abstract-state x (fieldQ y)
vpa-mutability-stype-fld-readonly-state x y = vpa-mutability-qq-readonly-state x (fieldQ y)

vpa-assignability : Q → A → A
vpa-assignability _ assignable = assignable
vpa-assignability mut rda = assignable
vpa-assignability _ _ = final

vpa-assignability-cs-ts : Q → A → A
vpa-assignability-cs-ts mut a = vpa-assignability mut a
vpa-assignability-cs-ts _ _ = final

vpa-mutability-bound : Q → QC → Q
vpa-mutability-bound x y = vpa-mutability-qq-abstract-state x (classQ y)

vpa-mutability-constructor-fld : QC → QF → Q
vpa-mutability-constructor-fld x = vpa-mutability-stype-fld-abstract-state (classQ x)

vpa-mutability-runtime : QR → Q → Q
vpa-mutability-runtime _ mut = mut
vpa-mutability-runtime _ imm = imm
vpa-mutability-runtime _ ro = ro
vpa-mutability-runtime _ lost = lost
vpa-mutability-runtime _ bot = bot
vpa-mutability-runtime mutR rdm = mut
vpa-mutability-runtime immR rdm = imm

vpa-mutability-rec-fld : QR → QF → Q
vpa-mutability-rec-fld x y = vpa-mutability-runtime x (fieldQ y)

vpa-mutability-object-creation : QR → QC → QR
vpa-mutability-object-creation _ mutC = mutR
vpa-mutability-object-creation _ immC = immR
vpa-mutability-object-creation x rdmC = x

concrete_assignable_implies_assignable : ∀ x a →
  vpa-assignability-cs-ts x a ≡ assignable → vpa-assignability x a ≡ assignable
concrete_assignable_implies_assignable mut _ h = h

vpa-mutability-readonly-state-mut-mut : vpa-mutability-qq-readonly-state mut mut ≡ mut
vpa-mutability-readonly-state-mut-mut = refl

vpa-mutability-type-readonly-state-mut-mut : ∀ c →
  vpa-mutability-tt-readonly-state (ty mut c) (ty mut c) ≡ ty mut c
vpa-mutability-type-readonly-state-mut-mut c = refl

vpa-mutability-field-readonly-state-mut-mut : vpa-mutability-stype-fld-readonly-state mut mutF ≡ mut
vpa-mutability-field-readonly-state-mut-mut = refl

vpa-mutability-field-readonly-state-ro-mut-is-lost : vpa-mutability-stype-fld-readonly-state ro mutF ≡ lost
vpa-mutability-field-readonly-state-ro-mut-is-lost = refl

vpa-mutability-field-readonly-state-ro-rdm-is-lost : vpa-mutability-stype-fld-readonly-state ro rdmF ≡ lost
vpa-mutability-field-readonly-state-ro-rdm-is-lost = refl

vpa-mutability-field-readonly-state-rdm-rdm : vpa-mutability-stype-fld-readonly-state rdm rdmF ≡ rdm
vpa-mutability-field-readonly-state-rdm-rdm = refl
