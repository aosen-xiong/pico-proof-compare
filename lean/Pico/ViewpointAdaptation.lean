import Pico.Syntax

namespace Pico
open q q_f q_c q_r a

def qf2q : q_f → q
  | Mut_f => Mut
  | Imm_f => Imm
  | RDM_f => RDM
  | RO_f => RO

def qc2q : q_c → q
  | Mut_c => Mut
  | Imm_c => Imm
  | RDM_c => RDM

def vpa_mutability_qq_abstract_state (r : q) : q → q
  | RDM => if r = RO then Lost else r
  | x => x

def vpa_mutability_qq_readonly_state (r : q) : q → q
  | Mut => if r = Mut then Mut else Lost
  | x => vpa_mutability_qq_abstract_state r x

def vpa_mutability_tt_abstract_state (r t : qualified_type) : qualified_type :=
  ⟨vpa_mutability_qq_abstract_state r.sqtype t.sqtype, t.sctype⟩

def vpa_mutability_tt_readonly_state (r t : qualified_type) : qualified_type :=
  ⟨vpa_mutability_qq_readonly_state r.sqtype t.sqtype, t.sctype⟩

def vpa_mutability_stype_fld_abstract_state (r : q) (f : q_f) :=
  vpa_mutability_qq_abstract_state r (qf2q f)

def vpa_mutability_stype_fld_readonly_state (r : q) (f : q_f) :=
  vpa_mutability_qq_readonly_state r (qf2q f)

theorem vpa_mutability_readonly_state_mut_mut :
    vpa_mutability_qq_readonly_state Mut Mut = Mut := rfl

theorem vpa_mutability_type_readonly_state_mut_mut (c : class_name) :
    vpa_mutability_tt_readonly_state ⟨Mut, c⟩ ⟨Mut, c⟩ = ⟨Mut, c⟩ := rfl

theorem vpa_mutability_field_readonly_state_mut_mut :
    vpa_mutability_stype_fld_readonly_state Mut Mut_f = Mut := rfl

theorem vpa_mutability_field_readonly_state_ro_mut_is_lost :
    vpa_mutability_stype_fld_readonly_state RO Mut_f = Lost := rfl

theorem vpa_mutability_field_readonly_state_ro_rdm_is_lost :
    vpa_mutability_stype_fld_readonly_state RO RDM_f = Lost := rfl

theorem vpa_mutability_field_readonly_state_rdm_rdm :
    vpa_mutability_stype_fld_readonly_state RDM RDM_f = RDM := rfl

def vpa_assignability : q → a → a
  | Mut, RDA | _, Assignable => Assignable
  | _, _ => Final

def vpa_assignability_cs_ts : q → a → a
  | Mut, RDA | Mut, Assignable => Assignable
  | _, _ => Final

theorem concrete_assignable_implies_assignable (r : q) (x : a) :
    vpa_assignability_cs_ts r x = Assignable → vpa_assignability r x = Assignable := by
  cases r <;> cases x <;> decide

def vpa_mutability_bound (r : q) (b : q_c) :=
  vpa_mutability_qq_abstract_state r (qc2q b)

def vpa_mutability_constructor_fld (r : q_c) (f : q_f) :=
  vpa_mutability_stype_fld_abstract_state (qc2q r) f

def vpa_mutability_runtime (r : q_r) : q → q
  | RDM => if r = Mut_r then Mut else Imm
  | x => x

def vpa_mutability_rec_fld (r : q_r) (f : q_f) :=
  vpa_mutability_runtime r (qf2q f)

def vpa_mutability_object_creation (r : q_r) : q_c → q_r
  | RDM_c => r
  | Imm_c => Imm_r
  | Mut_c => Mut_r

end Pico
