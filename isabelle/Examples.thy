theory Examples imports Writes begin

definition ex_table where
  "ex_table = [ClassDef (ClassSig RDM_c 0 None) (ClassBody [] (CtorSig RDM_c [(RDMQ,0)]) [])]"
definition ex_env :: "qualifier \<Rightarrow> qualified_type list" where
  "ex_env q = [(RDMQ,0),(q,0),(ROQ,0)]"

lemma create_example:
  "stmt_typing ex_table (ex_env (bound_q_of b)) ReadonlyState (SNew 2 b 0 [1]) (ex_env (bound_q_of b))"
  apply (rule st_create[where a="(ROQ,0)" and ts="[(bound_q_of b,0)]" and r="(RDMQ,0)"
    and k="CtorSig RDM_c [(RDMQ,0)]"])
  by (cases b; auto simp: ex_table_def ex_env_def wf_senv_def wf_stypeuse_def
    class_bound_def constructor_def_lookup_def gget_def adapt_def vpa_defs qsub_def
    intro!: qtype_sub base_refl)+
lemma object_creation_rdm_constructor_rdm_instantiation:
  "stmt_typing ex_table (ex_env RDMQ) ReadonlyState (SNew 2 RDM_c 0 [1]) (ex_env RDMQ)"
  using create_example[of RDM_c] by simp
lemma object_creation_rdm_constructor_imm_instantiation:
  "stmt_typing ex_table (ex_env ImmQ) ReadonlyState (SNew 2 Imm_c 0 [1]) (ex_env ImmQ)"
  using create_example[of Imm_c] by simp
lemma object_creation_rdm_constructor_mut_instantiation:
  "stmt_typing ex_table (ex_env MutQ) ReadonlyState (SNew 2 Mut_c 0 [1]) (ex_env MutQ)"
  using create_example[of Mut_c] by simp

definition witness where
  "witness = ClassDef (ClassSig RDM_c 0 None) (ClassBody [] (CtorSig RDM_c []) [])"
lemma witness_fields: "collect_fields [witness] 0 []"
  by (rule root[where d=witness]) (simp_all add: gget_def witness_def)
lemma witness_class_table_well_formed: "wf_class_table [witness]"
  using witness_fields by (auto simp: wf_class_table_def wf_class_def wf_constructor_object_def
    parent_lookup_def constructor_def_lookup_def class_bound_def gget_def witness_def Let_def split: if_splits)
lemma readonly_field_with_mutable_bound_is_well_formed:
  "wf_field [witness, ClassDef (ClassSig Mut_c 1 (Some 0)) (ClassBody [] (CtorSig RDM_c []) [])]
    (FieldDef (FieldType Final RO_f 1) 0)"
  by (simp add: wf_field_def wf_stypeuse_def class_bound_def gget_def qsub_def vpa_defs)

lemma mutable_bound_allows_mutable_receiver_override:
  "compatible [witness] Mut_c
    (MethodSig AbstractState (ROQ,0) 0 (MutQ,0) [])
    (MethodSig AbstractState (ROQ,0) 0 (RDMQ,0) [])"
  by (auto simp: compatible_def adapt_def qsub_def vpa_defs intro!: qtype_sub base_refl)
lemma behavioral_return_and_parameter_variance:
  "compatible [witness] Mut_c
    (MethodSig AbstractState (ImmQ,0) 1 (MutQ,0) [(ROQ,0)])
    (MethodSig AbstractState (ROQ,0) 1 (RDMQ,0) [(ImmQ,0)])"
  by (auto simp: compatible_def adapt_def qsub_def vpa_defs intro!: qtype_sub base_refl)
lemma mutable_bound_allows_mutable_return_through_rdm_contract:
  "compatible [witness] Mut_c
    (MethodSig ReadonlyState (MutQ,0) 2 (ROQ,0) [])
    (MethodSig ReadonlyState (RDMQ,0) 2 (RDMQ,0) [])"
  by (auto simp: compatible_def adapt_def qsub_def vpa_defs intro!: qtype_sub base_refl)
lemma rdm_bound_rejects_mutable_receiver_override:
  "\<not> compatible [witness] RDM_c
    (MethodSig AbstractState (ROQ,0) 0 (MutQ,0) [])
    (MethodSig AbstractState (ROQ,0) 0 (RDMQ,0) [])"
  by (auto simp: compatible_def adapt_def qsub_def vpa_defs intro!: qtype_sub base_refl)

definition example_field where "example_field = FieldDef (FieldType RDA RDM_f 0) 0"
definition example_ctor where "example_ctor = CtorSig Imm_c [(RDMQ,0)]"
definition example_child where
  "example_child = ClassDef (ClassSig Imm_c 1 (Some 0)) (ClassBody [example_field] example_ctor [])"
lemma rdm_constructor_parameter_is_adapted_with_immutable_field:
  "wf_constructor [witness,example_child] 1 example_ctor"
proof -
  have fields: "collect_fields [witness,example_child] 1 ([] @ cfields (cbody example_child))"
    apply (rule inherit[where p=0])
    apply (simp_all add: gget_def example_child_def)
    by (rule root[where d=witness]) (simp_all add: gget_def witness_def)
  show ?thesis unfolding wf_constructor_def
    apply (intro conjI)
    apply (simp add: class_bound_def gget_def example_child_def example_ctor_def)
    apply (simp add: wf_stypeuse_def class_bound_def gget_def witness_def example_ctor_def qsub_def vpa_defs)
    apply (intro exI conjI, rule fields)
    by (auto simp: example_child_def example_ctor_def example_field_def adapt_def vpa_defs qsub_def intro!: qtype_sub base_refl)
qed

lemma witness_runtime_configuration_well_formed:
  "config [witness] [(RDMQ,0)] [Iot 0] [Obj (Mut_r,0) []]"
  by (insert witness_class_table_well_formed, auto simp: config_def witness_class_table_well_formed wf_heap_def wf_obj_def wf_rtypeuse_def
    wf_renv_def valid_value_def wf_senv_def wf_stypeuse_def r_muttype_def r_type_def typed_value_def
    wf_r_typable_def context_ok_def class_bound_def gget_def qsub_def vpa_defs
    witness_def intro!: base_refl root[where d="ClassDef (ClassSig RDM_c 0 None) (ClassBody [] (CtorSig RDM_c []) [])"])

end
