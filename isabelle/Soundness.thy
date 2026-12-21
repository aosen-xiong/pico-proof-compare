theory Soundness imports CallFrame begin

lemma assignment_ok:
  "context_ok q a k \<Longrightarrow> slot_view s a v = Assignable \<Longrightarrow> vpa_assignability (runtime_q_of q) v \<noteq> Final"
  by (cases q; cases v; auto simp: context_ok_def slot_view_def vpa_defs split: if_splits)
lemma impossible_write:
  assumes w: "config t g r h" and gx: "gget g x = Some b" and rx: "gget r x = Some (Iot i)"
    and obj: "gget h i = Some u" and sf: "sf_assignability_rel t (snd b) f a"
    and rf: "sf_assignability_rel t (snd (rt_type u)) f v" and ok: "slot_view s (fst b) a = Assignable"
    and bad: "vpa_assignability (runtime_q_of (fst (rt_type u))) v = Final"
  shows False
proof -
  obtain k where env: "list_all2 (typed_value t h k) r g" using config_context[OF w] by blast
  have sub: "base_subtype t (snd (rt_type u)) (snd b)" and ctx: "context_ok (fst (rt_type u)) (fst b) k"
    using Forall2_nth_error[OF env rx gx] by (simp_all add: typed_value_def wf_r_typable_def r_type_def obj)
  have "v = a" by (rule sf_assignability_deterministic_rel[OF rf sf_assignability_subtyping[OF sub sf]])
  then show False using assignment_ok[OF ctx ok] bad by simp
qed

lemma well_typed_field_write_no_mutation_exp:
  "config t g r h \<Longrightarrow> stmt_typing t g m (SFldWrite x f y) z \<Longrightarrow>
   eval_stmt t r h (SFldWrite x f y) MUTATIONEXP r h \<Longrightarrow> False"
  by (erule stmt_typing.cases; erule inv3; auto intro: impossible_write)

lemma post_call:
  assumes w: "config t g r h" and ht: "stmt_typing t g m (SCall x n y zs) z"
    and ry: "gget r y = Some (Iot i)" and c: "r_basetype h i = Some e"
    and d: "find_method t e n u" and vs: "lookup_list r zs = Some xs"
    and run: "eval_stmt t (Iot i # xs) h (mbody_stmt (mbody u)) OK s j"
    and ret: "gget s (mreturn (mbody u)) = Some v"
    and ih: "\<And>b p a. config t b (Iot i # xs) h \<Longrightarrow> stmt_typing t b p (mbody_stmt (mbody u)) a \<Longrightarrow> config t a s j"
  shows "config t z (r[x := v]) j"
proof -
  let ?m = "msignature u"
  let ?r = "Iot i # xs"
  obtain p where sub: "base_subtype t e p" and wf: "wf_method t p u"
    using typed_call_target[OF w ht ry c d vs] by blast
  have target: "base_subtype t e (snd (mreceiver ?m))" by (simp add: wf_method_receiver_class[OF wf] sub)
  obtain a b where body: "stmt_typing t (initial_env ?m) (mscope ?m) (mbody_stmt (mbody u)) a"
    and gb: "gget a (mreturn (mbody u)) = Some b" and rb: "qualified_type_subtype t b (mret ?m)"
    using wf unfolding wf_method_def Let_def by blast
  have post: "config t a s j" by (rule ih[OF runtime_frame[OF w ht ry c d vs] body])
  have wt: "wf_class_table t" and wh: "wf_heap t j" using post unfolding config_def by auto
  have gr: "grows h j" unfolding grows_def by (metis old_runtime[OF run] r_type_def gget_dom map_option_eq_Some)
  have moved: "config t g r j" by (rule grow_config[OF w gr wh])
  have loc: "this_loc s = Some i" using receiver_fixed[OF body run] by simp
  obtain k where k: "r_muttype j i = Some k" and env: "list_all2 (typed_value t j k) s a"
    using config_context[OF post] by (auto simp: loc)
  have val: "typed_value t j k v (mret ?m)" by (rule widen_value[OF wh Forall2_nth_error[OF env ret gb] rb])
  have cj: "r_basetype j i = Some e" using c gr unfolding r_basetype_def grows_def by auto
  obtain a' b' d' where z: "z = g" and gx: "gget g x = Some a'" and gy: "gget g y = Some b'"
    and fd: "find_method t (snd b') n d'" and nz: "x \<noteq> 0"
    and rt: "qualified_type_subtype t (call_view m b' (mret (msignature d'))) a'"
    using ht by (cases rule: stmt_typing.cases) auto
  have ref: "refines t ?m (msignature d')" by (rule runtime_call_signature_refines[OF w gy ry c d fd])
  show ?thesis unfolding z
  proof (rule config_update[OF moved nz gx])
    fix l q assume l: "this_loc r = Some l" and q: "r_muttype j l = Some q"
    have corr: "list_all2 (typed_value t j q) r g" using moved l q unfolding config_def by blast
    have ty: "wf_r_typable t j i b' q" using Forall2_nth_error[OF corr ry gy] by (simp add: typed_value_def)
    show "typed_value t j q v a'" using val rt
      by (cases v; simp only: typed_value_def pvalue.case call_view_def;
          auto intro: refinement_preserves_call_result_abstract[OF wt wh cj k ty ref target]
            refinement_preserves_call_result_readonly[OF wt wh cj k ty ref target] split: if_splits)
  qed
qed

inductive_cases seq_typed: "stmt_typing t g m (SSeq a b) z"

lemma sound_eval:
  "eval_stmt t r h a k s j \<Longrightarrow> config t g r h \<Longrightarrow> stmt_typing t g m a z \<Longrightarrow>
   k \<noteq> MUTATIONEXP \<and> (k = OK \<longrightarrow> config t z s j)"
proof (induction arbitrary: g m z rule: eval_stmt.induct)
  case ev_skip
  then show ?case by (auto intro: preservation_skip)
next
  case ev_local
  then show ?case by (simp only: outcome.distinct; meson preservation_local_ok eval_stmt.ev_local)
next
  case ev_assign
  then show ?case by (simp only: outcome.distinct; meson preservation_varass_ok eval_stmt.ev_assign)
next
  case ev_write
  then show ?case by (simp only: outcome.distinct; meson preservation_fldwrite_ok eval_stmt.ev_write)
next
  case ev_final
  then show ?case by (meson well_typed_field_write_no_mutation_exp eval_stmt.ev_final)
next
  case ev_new
  then show ?case by (simp only: outcome.distinct; meson preservation_new_ok eval_stmt.ev_new)
next
  case ev_call
  show ?case using ev_call.prems ev_call.hyps ev_call.IH
    by (simp only: outcome.distinct; blast intro: post_call)
next
  case ev_call_error
  then show ?case by (meson typed_call_has_wf_callee_frame)
next
  case ev_seq
  then show ?case by (elim seq_typed, blast)
next
  case ev_stop
  then show ?case by (elim seq_typed, blast)
qed simp_all

lemma preservation_pico:
  "config t g r h \<Longrightarrow> stmt_typing t g m a z \<Longrightarrow> eval_stmt t r h a OK s j \<Longrightarrow> config t z s j"
  by (meson sound_eval)

lemma well_typed_no_mutation_exp:
  "config t g r h \<Longrightarrow> stmt_typing t g m a z \<Longrightarrow> eval_stmt t r h a MUTATIONEXP s j \<Longrightarrow> False"
  by (meson sound_eval)

end
