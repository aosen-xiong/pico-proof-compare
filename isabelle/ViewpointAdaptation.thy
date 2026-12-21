theory ViewpointAdaptation
  imports Qualifiers
begin

fun field_q_of :: "field_q \<Rightarrow> qualifier" where
  "field_q_of Mut_f = MutQ"
| "field_q_of Imm_f = ImmQ"
| "field_q_of RDM_f = RDMQ"
| "field_q_of RO_f = ROQ"

fun bound_q_of :: "bound_q \<Rightarrow> qualifier" where
  "bound_q_of Mut_c = MutQ"
| "bound_q_of Imm_c = ImmQ"
| "bound_q_of RDM_c = RDMQ"

fun runtime_q_of :: "runtime_q \<Rightarrow> qualifier" where
  "runtime_q_of Mut_r = MutQ"
| "runtime_q_of Imm_r = ImmQ"

definition vpa_mutability_qq_abstract_state :: "qualifier \<Rightarrow> qualifier \<Rightarrow> qualifier" where
  "vpa_mutability_qq_abstract_state x y =
     (if y = RDMQ then (if x = ROQ then LostQ else x) else y)"

definition vpa_mutability_qq_readonly_state where
  "vpa_mutability_qq_readonly_state x y =
     (if y = MutQ \<and> x \<noteq> MutQ then LostQ else vpa_mutability_qq_abstract_state x y)"

type_synonym qualified_type = "qualifier \<times> nat"

definition vpa_mutability_tt_abstract_state :: "qualified_type \<Rightarrow> qualified_type \<Rightarrow> qualified_type" where
  "vpa_mutability_tt_abstract_state x y =
     (vpa_mutability_qq_abstract_state (fst x) (fst y), snd y)"

definition vpa_mutability_tt_readonly_state :: "qualified_type \<Rightarrow> qualified_type \<Rightarrow> qualified_type" where
  "vpa_mutability_tt_readonly_state x y =
     (vpa_mutability_qq_readonly_state (fst x) (fst y), snd y)"

definition vpa_mutability_stype_fld_abstract_state where
  "vpa_mutability_stype_fld_abstract_state x f = vpa_mutability_qq_abstract_state x (field_q_of f)"

definition vpa_mutability_stype_fld_readonly_state where
  "vpa_mutability_stype_fld_readonly_state x f = vpa_mutability_qq_readonly_state x (field_q_of f)"

definition vpa_assignability where
  "vpa_assignability x a =
     (if a = Assignable \<or> (x = MutQ \<and> a = RDA) then Assignable else Final)"

definition vpa_assignability_cs_ts where
  "vpa_assignability_cs_ts x a = (if x = MutQ then vpa_assignability x a else Final)"

lemma concrete_assignable_implies_assignable:
  "vpa_assignability_cs_ts x a = Assignable \<Longrightarrow> vpa_assignability x a = Assignable"
  by (auto simp: vpa_assignability_cs_ts_def split: if_splits)

definition vpa_mutability_bound where
  "vpa_mutability_bound x c = vpa_mutability_qq_abstract_state x (bound_q_of c)"

definition vpa_mutability_constructor_fld where
  "vpa_mutability_constructor_fld c f = vpa_mutability_stype_fld_abstract_state (bound_q_of c) f"

definition vpa_mutability_runtime where
  "vpa_mutability_runtime r y = vpa_mutability_qq_abstract_state (runtime_q_of r) y"

definition vpa_mutability_rec_fld where
  "vpa_mutability_rec_fld r f = vpa_mutability_runtime r (field_q_of f)"

fun vpa_mutability_object_creation :: "runtime_q \<Rightarrow> bound_q \<Rightarrow> runtime_q" where
  "vpa_mutability_object_creation r Mut_c = Mut_r"
| "vpa_mutability_object_creation r Imm_c = Imm_r"
| "vpa_mutability_object_creation r RDM_c = r"

lemmas vpa_defs = vpa_mutability_qq_abstract_state_def vpa_mutability_qq_readonly_state_def
  vpa_mutability_stype_fld_abstract_state_def vpa_mutability_stype_fld_readonly_state_def
  vpa_assignability_def vpa_assignability_cs_ts_def vpa_mutability_bound_def
  vpa_mutability_constructor_fld_def vpa_mutability_runtime_def vpa_mutability_rec_fld_def

lemma vpa_mutability_type_readonly_state_mut_mut:
  "vpa_mutability_tt_readonly_state (MutQ, c) (MutQ, c) = (MutQ, c)"
  by (simp add: vpa_mutability_tt_readonly_state_def vpa_defs)

lemma vpa_mutability_field_readonly_state_mut_mut:
  "vpa_mutability_stype_fld_readonly_state MutQ Mut_f = MutQ"
  by (simp add: vpa_defs)
lemma vpa_mutability_field_readonly_state_ro_mut_is_lost:
  "vpa_mutability_stype_fld_readonly_state ROQ Mut_f = LostQ"
  by (simp add: vpa_defs)
lemma vpa_mutability_field_readonly_state_ro_rdm_is_lost:
  "vpa_mutability_stype_fld_readonly_state ROQ RDM_f = LostQ"
  by (simp add: vpa_defs)
lemma vpa_mutability_field_readonly_state_rdm_rdm:
  "vpa_mutability_stype_fld_readonly_state RDMQ RDM_f = RDMQ"
  by (simp add: vpa_defs)
lemma vpa_mutability_readonly_state_mut_mut:
  "vpa_mutability_qq_readonly_state MutQ MutQ = MutQ"
  by (simp add: vpa_defs)

end
