theory CallFrame imports HeapChange begin

lemma view_class: "snd (call_view m a b) = snd b"
  by (simp add: call_view_def vpa_mutability_tt_sctype_abstract_state vpa_mutability_tt_sctype_readonly_state)
lemma receiver_ok:
  "context_ok k (fst a) p \<Longrightarrow> qsub (fst a) (fst (call_view m a b)) \<Longrightarrow> context_ok k (fst b) k"
  by (cases p; cases k; auto simp: call_view_def vpa_mutability_tt_abstract_state_def
    vpa_mutability_tt_readonly_state_def context_ok_def qsub_def vpa_defs split: if_splits)
lemma parameter_ok:
  "context_ok k (fst a) p \<Longrightarrow> context_ok r x p \<Longrightarrow> qsub x (fst (call_view m a b)) \<Longrightarrow> context_ok r (fst b) k"
  by (cases p; cases k; cases r; auto simp: call_view_def vpa_mutability_tt_abstract_state_def
    vpa_mutability_tt_readonly_state_def context_ok_def qsub_def vpa_defs split: if_splits)
lemma parameter_typed:
  "context_ok k (fst a) p \<Longrightarrow> typed_value t h p v x \<Longrightarrow> qualified_type_subtype t x (call_view m a b) \<Longrightarrow>
    typed_value t h k v b"
  by (frule qualified_type_subtype_base_subtype, drule qualified_type_subtype_q_subtype,
      cases v; simp only: typed_value_def wf_r_typable_def pvalue.case view_class;
      meson base_trans parameter_ok)

lemma frame:
  assumes w: "config t g r h" and ry: "gget r y = Some (Iot i)" and base: "r_basetype h i = Some c"
    and d: "find_method t (snd a) n u" and gy: "gget g y = Some a" and gs: "lookup_list g zs = Some ts"
    and "gget g 0 = Some l" and rs: "lookup_list r zs = Some vs"
    and rec: "qualified_type_subtype t a (call_view m a (mreceiver (msignature u))) \<or>
      (fst a = ROQ \<and> recv (msignature u) = RDMQ \<and> base_subtype t (snd a) (snd (mreceiver (msignature u))))"
    and pars: "list_all2 (\<lambda>x b. qualified_type_subtype t x (call_view m a b)) ts (mparams (msignature u))"
  shows "config t (initial_env (msignature u)) (Iot i # vs) h"
proof -
  let ?b = "mreceiver (msignature u)"
  have wt: "wf_class_table t" and wh: "wf_heap t h" and wr: "wf_renv t r h" and wg: "wf_senv t g"
    using w unfolding config_def by auto
  have dom: "snd a < length t" by (rule senv_var_domain[OF wg gy])
  have env: "wf_senv t (initial_env (msignature u))"
    using method_body_well_typed_by_find[OF wt dom d] by (blast dest: stmt_typing_wf_env)
  obtain j p where j: "this_loc r = Some j" "r_muttype h j = Some p"
    and corr: "list_all2 (typed_value t h p) r g" using config_context[OF w] by blast
  obtain q where q: "r_type h i = Some q" "base_subtype t (snd q) (snd a)" "context_ok (fst q) (fst a) p"
    using Forall2_nth_error[OF corr ry gy] by (auto simp: typed_value_def wf_r_typable_def)
  have mu: "r_muttype h i = Some (fst q)" by (simp add: r_muttype_def q)
  have sub: "base_subtype t (snd a) (snd ?b)" using rec qualified_type_subtype_base_subtype view_class by metis
  have cq: "context_ok (fst q) (fst ?b) (fst q)"
  using rec proof (elim disjE)
    assume h: "qualified_type_subtype t a (call_view m a ?b)"
    show ?thesis by (rule receiver_ok[OF q(3) qualified_type_subtype_q_subtype[OF h]])
  next
    assume "fst a = ROQ \<and> fst ?b = RDMQ \<and> base_subtype t (snd a) (snd ?b)"
    then show ?thesis by (cases "fst q"; simp add: context_ok_def vpa_defs)
  qed
  have rc: "typed_value t h (fst q) (Iot i) ?b"
    by (simp add: typed_value_def wf_r_typable_def q cq base_trans[OF q(2) sub])
  have args: "list_all2 (typed_value t h (fst q)) vs (mparams (msignature u))"
    by (rule list_all2_trans[OF _ runtime_lookup_list_preserves_typing[OF j w gs rs] pars],
        erule (1) parameter_typed[OF q(3)])
  have pair: "list_all2 (typed_value t h (fst q)) (Iot i # vs) (initial_env (msignature u))"
    using rc args by simp
  have good: "valid_value h (Iot i)" by (rule valid_typed[OF rc])
  have i: "i < length h" using good by (auto simp: valid_value_def gget_def split: if_splits)
  have re: "wf_renv t (Iot i # vs) h" using good i runtime_lookup_list_preserves_wf_values[OF wr rs]
    by (simp add: wf_renv_def)
  show ?thesis unfolding config_def using wt wh env re pair list_all2_lengthD[OF pair] by (auto simp: mu)
qed
lemmas callee_frame_wf_abs = frame[where m=AbstractState, simplified call_view_def readonly_scope_def]
lemmas callee_frame_wf_rs_ts = frame[where m=ReadonlyState, simplified call_view_def readonly_scope_def]

lemma runtime_frame:
  assumes w: "config t g r h" and ht: "stmt_typing t g m (SCall x n y zs) z"
    and ry: "gget r y = Some (Iot i)" and c: "r_basetype h i = Some e"
    and d: "find_method t e n u" and vs: "lookup_list r zs = Some xs"
  shows "config t (initial_env (msignature u)) (Iot i # xs) h"
proof -
  have wt: "wf_class_table t" and wh: "wf_heap t h" using w unfolding config_def by auto
  obtain p where p: "base_subtype t e p" "wf_method t p u"
    using method_lookup_in_wellformed_inherited[OF wt r_basetype_in_dom[OF wh c] d] by blast
  have sub: "base_subtype t e (snd (mreceiver (msignature u)))"
    using p(1) by (simp add: wf_method_receiver_class[OF p(2)])
  from ht show ?thesis
    apply (cases rule: stmt_typing.cases)
    apply (hypsubst)
    apply (rule refinement_preserves_callee_frame[OF _ _ c sub])
     apply (rule runtime_call_signature_refines[OF w _ ry c d], assumption+)
    by (rule frame[OF w ry c _ _ _ _ vs, where m=m], assumption+)
qed

lemma typed_call_target:
  assumes w: "config t g r h" and ht: "stmt_typing t g m (SCall x n y zs) z"
    and ry: "gget r y = Some (Iot i)" and c: "r_basetype h i = Some e"
    and d: "find_method t e n u" and vs: "lookup_list r zs = Some xs"
  shows "\<exists>p a b. base_subtype t e p \<and> find_class t p = Some a \<and> u \<in> set (cmethods (cbody a)) \<and>
    wf_method t p u \<and> stmt_typing t (initial_env (msignature u)) (mscope (msignature u)) (mbody_stmt (mbody u)) b \<and>
    config t (initial_env (msignature u)) (Iot i # xs) h"
proof -
  have wt: "wf_class_table t" and wh: "wf_heap t h" using w unfolding config_def by auto
  have dom: "e < length t" by (rule r_basetype_in_dom[OF wh c])
  show ?thesis using method_lookup_in_wellformed_inherited[OF wt dom d]
    method_body_well_typed_by_find[OF wt dom d] runtime_frame[OF assms] by blast
qed

lemma typed_call_has_wf_callee_frame:
  "config t g r h \<Longrightarrow> stmt_typing t g m (SCall x n y zs) z \<Longrightarrow> gget r y = Some (Iot i) \<Longrightarrow>
    r_basetype h i = Some e \<Longrightarrow> find_method t e n u \<Longrightarrow> lookup_list r zs = Some xs \<Longrightarrow>
    \<exists>b. stmt_typing t (initial_env (msignature u)) (mscope (msignature u)) (mbody_stmt (mbody u)) b \<and>
      config t (initial_env (msignature u)) (Iot i # xs) h"
  by (drule (5) typed_call_target, blast)

lemma typed_safe_call_runtime_no_mutable_roots:
  assumes w: "config t g r h" and ht: "stmt_typing t g m (SCall x n y zs) z" and safe: "readonly_scope m"
    and ry: "gget r y = Some (Iot i)" and c: "r_basetype h i = Some e" and d: "find_method t e n u"
  shows "no_mutable_roots (msignature u)"
proof -
  have wt: "wf_class_table t" and wh: "wf_heap t h" using w unfolding config_def by auto
  obtain p where p: "wf_method t p u"
    using method_lookup_in_wellformed_inherited[OF wt r_basetype_in_dom[OF wh c] d] by blast
  have "scope_sub (mscope (msignature u)) m" using ht
    by (cases rule: stmt_typing.cases) (metis runtime_call_scope_eq[OF w _ ry c d])
  then show ?thesis by (rule wf_method_readonly_roots[OF p readonly_state_submethod[OF safe]])
qed

end
