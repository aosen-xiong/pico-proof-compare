theory ReadonlyFrame imports Confinement begin

lemma readonly_field_write_preservation:
  assumes gx: "gget g x = Some a" and ro: "fst a = ROQ" and w: "config t g r h"
    and ht: "stmt_typing t g m (SFldWrite x f y) z" and "readonly_scope m"
    and ev: "eval_stmt t r h (SFldWrite x f y) OK s j" and rx: "gget r x = Some (Iot i)"
    and start: "gget h i = Some (Obj (q,c) vs)" and guard: "protected_field t c n"
  shows "unchanged j i (q,c) vs n"
proof -
  obtain k where k: "sf_assignability_rel t (snd a) f k" "slot_view m (fst a) k = Assignable"
    using ht gx by (cases rule: stmt_typing.cases) auto
  have eq: "k = Assignable" using k(2) by (auto simp: slot_view_def ro vpa_defs split: if_splits)
  have base: "r_basetype h i = Some c" by (simp add: r_basetype_def r_type_def start)
  have rel: "sf_assignability_rel t c f k"
    by (rule sf_assignability_subtyping[OF runtime_value_base_subtype[OF w gx rx base] k(1)])
  have diff: "n \<noteq> f" using guard rel eq unfolding protected_field_def
    by (metis sf_assignability_deterministic_rel assignability.distinct)
  show ?thesis using ev by (cases rule: inv3) (auto intro: same_other[OF start] simp: diff)
qed
lemma readonly_field_write_preservation_with_end:
  "gget g x = Some a \<Longrightarrow> fst a = ROQ \<Longrightarrow> config t g r h \<Longrightarrow> stmt_typing t g m (SFldWrite x f y) z \<Longrightarrow>
   readonly_scope m \<Longrightarrow> eval_stmt t r h (SFldWrite x f y) OK s j \<Longrightarrow> gget r x = Some (Iot i) \<Longrightarrow>
   gget h i = Some (Obj (q,c) vs) \<Longrightarrow> gget j i = Some (Obj (q,c) ws) \<Longrightarrow>
   protected_field t c n \<Longrightarrow> gget vs n = gget ws n"
  by (meson readonly_field_write_preservation unchanged_end)

lemma callee_frame_respects_protected_set:
  "config t (initial_env m) (Iot i # vs) h \<Longrightarrow> no_mutable_roots m \<Longrightarrow>
   env_respects (initial_reachable h (Iot i # vs)) (initial_env m) (Iot i # vs)"
  unfolding no_mutable_roots_def env_respects_def
  apply (intro allI impI)
  apply (drule (1) Forall_nth_error)
  apply assumption
  done

definition reachable_vals where
  "reachable_vals h vs l \<longleftrightarrow> (\<exists>i. Iot i \<in> set vs \<and> reachable h i l)"
lemma reachable_locations_subset_reachable_from_method_frame:
  "reachable_vals h (Iot i # vs) l \<Longrightarrow> initial_reachable h (Iot i # vs) l"
  unfolding reachable_vals_def initial_reachable_def in_set_conv_nth gget_def by auto

lemma successful_typed_safe_call_body:
  assumes a: "gget g y = Some b" and d: "find_method t (snd b) n p" and w: "config t g r h"
    and ht: "stmt_typing t g m (SCall x n y zs) z" and ev: "eval_stmt t r h (SCall x n y zs) OK s j"
    and rx: "gget r y = Some (Iot i)" and args: "lookup_list r zs = Some vs" and safe: "readonly_scope m"
  shows "\<exists>u k r'. refines t (msignature u) (msignature p) \<and>
    stmt_typing t (initial_env (msignature u)) (mscope (msignature u)) (mbody_stmt (mbody u)) k \<and>
    config t (initial_env (msignature u)) (Iot i # vs) h \<and>
    eval_stmt t (Iot i # vs) h (mbody_stmt (mbody u)) OK r' j \<and>
    no_mutable_roots (msignature u) \<and> readonly_scope (mscope (msignature u)) \<and> scope_sub (mscope (msignature u)) m"
proof -
  obtain e u r' where c: "r_basetype h i = Some e" and f: "find_method t e n u"
    and run: "eval_stmt t (Iot i # vs) h (mbody_stmt (mbody u)) OK r' j"
    using ev rx args by (cases rule: inv5) auto
  note sc = runtime_scope[OF w ht rx c f]
  show ?thesis using runtime_call_signature_refines[OF w a rx c f d] typed_call_target[OF w ht rx c f args]
    run typed_safe_call_runtime_no_mutable_roots[OF w ht safe rx c f] readonly_state_submethod[OF safe sc] sc
    by blast
qed

end
