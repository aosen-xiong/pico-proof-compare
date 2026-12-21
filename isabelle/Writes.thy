theory Writes imports Immutable begin

lemma wf_config_variable_typable:
  assumes w: "config t g r h" and gx: "gget g x = Some a" and rx: "gget r x = Some (Iot i)"
  shows "\<exists>q. wf_r_typable t h i a q"
proof -
  obtain q where env: "list_all2 (typed_value t h q) r g" using config_context[OF w] by blast
  show ?thesis using Forall2_nth_error[OF env rx gx] by (auto simp: typed_value_def)
qed

lemma concrete_assignability_field_write_requires_mutable_receiver:
  assumes sc: "strict_scope m" and ht: "stmt_typing t g m (SFldWrite x f y) z"
  shows "\<exists>b. gget g x = Some b \<and> fst b = MutQ"
proof -
  obtain b k where gx: "gget g x = Some b" and k: "slot_view m (fst b) k = Assignable"
    using ht by (cases rule: stmt_typing.cases) auto
  have "fst b = MutQ" using sc k by (auto simp: slot_view_def vpa_defs split: if_splits)
  then show ?thesis using gx by blast
qed
lemma ts_strict: "strict_scope TransitiveState" by (simp add: strict_scope_def)
lemma cs_strict: "strict_scope ConcreteState" by (simp add: strict_scope_def)
lemmas transitive_state_field_write_requires_mutable_receiver =
  concrete_assignability_field_write_requires_mutable_receiver[OF ts_strict]

lemma concrete_assignability_write_cannot_target_immutable:
  assumes sc: "strict_scope m" and w: "config t g r h" and ht: "stmt_typing t g m (SFldWrite x f y) z"
    and rx: "gget r x = Some (Iot i)" and start: "gget h i = Some (Obj (Imm_r,c) vs)"
  shows False
proof -
  obtain b where gx: "gget g x = Some b" and mut: "fst b = MutQ"
    using concrete_assignability_field_write_requires_mutable_receiver[OF sc ht] by blast
  show False using wf_config_variable_typable[OF w gx rx]
    by (simp add: wf_r_typable_def r_type_def start mut context_ok_def vpa_defs)
qed
lemmas concrete_state_write_cannot_target_immutable = concrete_assignability_write_cannot_target_immutable[OF cs_strict]
lemmas transitive_state_write_cannot_target_immutable = concrete_assignability_write_cannot_target_immutable[OF ts_strict]

lemma allocation_then_skip_executes:
  "gget r 0 = Some (Iot i) \<Longrightarrow> lookup_list r xs = Some vs \<Longrightarrow> r_muttype h i = Some q \<Longrightarrow>
   vpa_mutability_object_creation q b = k \<Longrightarrow> u = Obj (k,c) vs \<Longrightarrow> j = h @ [u] \<Longrightarrow>
   s = r[x := Iot (length h)] \<Longrightarrow> eval_stmt t r h (SSeq (SNew x b c xs) SSkip) OK s j"
  by (metis ev_seq ev_new ev_skip)
lemmas field_write_npe_executes = ev_write_null
lemmas field_write_mutation_exception_executes = ev_final
lemma sequence_propagates_npe:
  "eval_stmt t r h a NPE s j \<Longrightarrow> eval_stmt t r h (SSeq a b) NPE s j"
  by (rule ev_stop) auto
lemma sequence_propagates_mutation_exception:
  "eval_stmt t r h a MUTATIONEXP s j \<Longrightarrow> eval_stmt t r h (SSeq a b) MUTATIONEXP s j"
  by (rule ev_stop) auto

end
