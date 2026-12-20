module ViewpointAdaptation {
  import opened Pico
  import opened Syntax

  function Qf(q: QF): Q {
    match q case Mut_f => Mut case Imm_f => Imm case RDM_f => RDM case RO_f => RO
  }
  function Qc(q: QC): Q {
    match q case Mut_c => Mut case Imm_c => Imm case RDM_c => RDM
  }
  function vpa_mutability_qq_abstract_state(x: Q, y: Q): Q {
    if y != RDM then y else if x == RO then Lost else x
  }
  function vpa_mutability_qq_readonly_state(x: Q, y: Q): Q {
    if y == Mut && x != Mut then Lost else vpa_mutability_qq_abstract_state(x,y)
  }
  function vpa_mutability_tt_abstract_state(x: Ty, y: Ty): Ty {
    Ty(vpa_mutability_qq_abstract_state(x.q,y.q), y.c)
  }
  function vpa_mutability_tt_readonly_state(x: Ty, y: Ty): Ty {
    Ty(vpa_mutability_qq_readonly_state(x.q,y.q), y.c)
  }
  function vpa_mutability_stype_fld_abstract_state(x: Q, y: QF): Q {
    vpa_mutability_qq_abstract_state(x,Qf(y))
  }
  function vpa_mutability_stype_fld_readonly_state(x: Q, y: QF): Q {
    vpa_mutability_qq_readonly_state(x,Qf(y))
  }
  function vpa_assignability(x: Q, a: A): A {
    if a == Assignable || (x == Mut && a == RDA) then Assignable else Final
  }
  function vpa_assignability_cs_ts(x: Q, a: A): A {
    if x == Mut && a != Final then Assignable else Final
  }
  function vpa_mutability_bound(x: Q, y: QC): Q {
    vpa_mutability_qq_abstract_state(x,Qc(y))
  }
  function vpa_mutability_constructor_fld(x: QC, y: QF): Q {
    vpa_mutability_stype_fld_abstract_state(Qc(x),y)
  }
  function vpa_mutability_runtime(x: QR, y: Q): Q {
    if y != RDM then y else if x == Mut_r then Mut else Imm
  }
  function vpa_mutability_rec_fld(x: QR, y: QF): Q {
    vpa_mutability_runtime(x,Qf(y))
  }
  function vpa_mutability_object_creation(x: QR, y: QC): QR {
    match y case RDM_c => x case Mut_c => Mut_r case Imm_c => Imm_r
  }

  lemma vpa_mutability_readonly_state_mut_mut()
    ensures vpa_mutability_qq_readonly_state(Mut,Mut) == Mut
  {}
  lemma vpa_mutability_type_readonly_state_mut_mut(c: ClassName)
    ensures vpa_mutability_tt_readonly_state(Ty(Mut,c),Ty(Mut,c)) == Ty(Mut,c)
  {}
  lemma vpa_mutability_field_readonly_state_mut_mut()
    ensures vpa_mutability_stype_fld_readonly_state(Mut,Mut_f) == Mut
  {}
  lemma vpa_mutability_field_readonly_state_ro_mut_is_lost()
    ensures vpa_mutability_stype_fld_readonly_state(RO,Mut_f) == Lost
  {}
  lemma vpa_mutability_field_readonly_state_ro_rdm_is_lost()
    ensures vpa_mutability_stype_fld_readonly_state(RO,RDM_f) == Lost
  {}
  lemma vpa_mutability_field_readonly_state_rdm_rdm()
    ensures vpa_mutability_stype_fld_readonly_state(RDM,RDM_f) == RDM
  {}
  lemma concrete_assignable_implies_assignable(x: Q, a: A)
    requires vpa_assignability_cs_ts(x,a) == Assignable
    ensures vpa_assignability(x,a) == Assignable
  {}
}
