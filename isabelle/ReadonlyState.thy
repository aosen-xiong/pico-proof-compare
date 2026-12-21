theory ReadonlyState imports LabelProof begin

definition initial_pal where "initial_pal = Pal 0 1 0 (\<lambda>x y. x=1 \<longrightarrow> y=1)"
lemma initial_valid: "valid_pal initial_pal"
  by (simp add: valid_pal_def initial_pal_def)
lemma initial_graph: "graph_ok initial_pal (\<lambda>_. 0) t h"
proof -
  have "\<And>d. link initial_pal 0 0 d" by (case_tac d; simp add: initial_pal_def)
  then show ?thesis unfolding graph_ok_def by (auto simp: initial_pal_def)
qed
lemma initial_vars:
  assumes w: "config t g r h" and conf: "env_respects (initial_reachable h r) g r"
  shows "vars_ok initial_pal (\<lambda>_. 0) g r"
proof (unfold vars_ok_def, intro allI impI)
  fix x i a assume a: "gget g x = Some a" and v: "gget r x = Some (Iot i)"
  have reach: "initial_reachable h r i" using v r_self[OF wf_config_value_dom[OF w v]] unfolding initial_reachable_def by blast
  have "fst a \<in> {ROQ,LostQ,RDMQ,ImmQ}" using conf a v reach unfolding env_respects_def by blast
  then show "tag initial_pal (fst a) 0" by (auto simp: initial_pal_def)
qed

lemma statement_guard:
  assumes conf: "env_respects (initial_reachable h r) g r" and w: "config t g r h"
    and ht: "stmt_typing t g m a z" and safe: "readonly_scope m" and ev: "eval_stmt t r h a OK s j"
    and start: "gget h i = Some (Obj (q,c) vs)" and guard: "protected_field t c n \<or> strict_scope m"
  shows "unchanged j i (q,c) vs n"
proof -
  have ctx: "ctx_ok initial_pal r h" by (simp add: ctx_ok_def initial_pal_def)
  have out: "guards initial_pal (\<lambda>_. 0) t m h j"
    using preserve_labels[OF ev refl w ht safe initial_valid initial_graph initial_vars[OF w conf] ctx] by blast
  have low: "(0::nat) \<noteq> hi initial_pal" by (simp add: initial_pal_def)
  show ?thesis using out low start guard unfolding guards_def by blast
qed
lemma ts_safe: "readonly_scope TransitiveState" by (simp add: readonly_scope_def)
lemma readonly_state_statement_preservation:
  "env_respects (initial_reachable h r) g r \<Longrightarrow> config t g r h \<Longrightarrow> stmt_typing t g m a z \<Longrightarrow>
    readonly_scope m \<Longrightarrow> eval_stmt t r h a OK s j \<Longrightarrow> initial_reachable h r i \<Longrightarrow>
    gget h i = Some (Obj (q,c) vs) \<Longrightarrow> gget j i = Some (Obj (q,c) ws) \<Longrightarrow> protected_field t c n \<Longrightarrow>
    gget vs n = gget ws n"
  by (meson statement_guard unchanged_end)
lemma transitive_state_statement_preservation:
  "env_respects (initial_reachable h r) g r \<Longrightarrow> config t g r h \<Longrightarrow> stmt_typing t g TransitiveState a z \<Longrightarrow>
    eval_stmt t r h a OK s j \<Longrightarrow> initial_reachable h r i \<Longrightarrow>
    gget h i = Some (Obj (q,c) vs) \<Longrightarrow> gget j i = Some (Obj (q,c) ws) \<Longrightarrow> gget vs n = gget ws n"
  by (meson statement_guard ts_safe ts_strict unchanged_end)

lemma call_guard:
  assumes gy: "gget g y = Some b" and stat: "find_method t (snd b) n p" and w: "config t g r h"
    and ht: "stmt_typing t g m (SCall x n y zs) z" and safe: "readonly_scope m"
    and ev: "eval_stmt t r h (SCall x n y zs) OK s j" and ry: "gget r y = Some (Iot l)"
    and args: "lookup_list r zs = Some xs" and start: "gget h i = Some (Obj (q,c) vs)"
    and guard: "protected_field t c f \<or> strict_scope m"
  shows "unchanged j i (q,c) vs f"
proof -
  obtain u k r' where body: "stmt_typing t (initial_env (msignature u)) (mscope (msignature u)) (mbody_stmt (mbody u)) k"
    and cfg: "config t (initial_env (msignature u)) (Iot l # xs) h"
    and run: "eval_stmt t (Iot l # xs) h (mbody_stmt (mbody u)) OK r' j"
    and roots: "no_mutable_roots (msignature u)" and sc: "readonly_scope (mscope (msignature u))"
    and sub: "scope_sub (mscope (msignature u)) m"
    using successful_typed_safe_call_body[OF gy stat w ht ev ry args safe] by blast
  show ?thesis by (rule statement_guard[OF callee_frame_respects_protected_set[OF cfg roots] cfg body sc run start])
    (use guard concrete_assignability_submethod[OF _ sub] in blast)
qed
lemma readonly_state_preservation:
  "gget g y = Some b \<Longrightarrow> find_method t (snd b) n p \<Longrightarrow> config t g r h \<Longrightarrow>
   stmt_typing t g m (SCall x n y zs) z \<Longrightarrow> readonly_scope m \<Longrightarrow> eval_stmt t r h (SCall x n y zs) OK s j \<Longrightarrow>
   gget r y = Some (Iot l) \<Longrightarrow> lookup_list r zs = Some xs \<Longrightarrow> reachable_vals h (Iot l # xs) i \<Longrightarrow>
   gget h i = Some (Obj (q,c) vs) \<Longrightarrow> protected_field t c f \<Longrightarrow>
   unchanged j i (q,c) vs f"
  by (meson call_guard)
lemma readonly_state_preservation_with_end:
  "gget g y = Some b \<Longrightarrow> find_method t (snd b) n p \<Longrightarrow> config t g r h \<Longrightarrow>
   stmt_typing t g m (SCall x n y zs) z \<Longrightarrow> readonly_scope m \<Longrightarrow> eval_stmt t r h (SCall x n y zs) OK s j \<Longrightarrow>
   gget r y = Some (Iot l) \<Longrightarrow> lookup_list r zs = Some xs \<Longrightarrow> reachable_vals h (Iot l # xs) i \<Longrightarrow>
   gget h i = Some (Obj (q,c) vs) \<Longrightarrow> gget j i = Some (Obj (q,c) ws) \<Longrightarrow> protected_field t c f \<Longrightarrow>
   gget vs f = gget ws f"
  by (meson readonly_state_preservation unchanged_end)
lemma transitive_state_preservation:
  "gget g y = Some b \<Longrightarrow> find_method t (snd b) n p \<Longrightarrow> config t g r h \<Longrightarrow>
   stmt_typing t g TransitiveState (SCall x n y zs) z \<Longrightarrow> eval_stmt t r h (SCall x n y zs) OK s j \<Longrightarrow>
   gget r y = Some (Iot l) \<Longrightarrow> lookup_list r zs = Some xs \<Longrightarrow> reachable_vals h (Iot l # xs) i \<Longrightarrow>
   gget h i = Some (Obj (q,c) vs) \<Longrightarrow>
   unchanged j i (q,c) vs f"
  by (meson call_guard ts_safe ts_strict)
lemma transitive_state_preservation_with_end:
  "gget g y = Some b \<Longrightarrow> find_method t (snd b) n p \<Longrightarrow> config t g r h \<Longrightarrow>
   stmt_typing t g TransitiveState (SCall x n y zs) z \<Longrightarrow> eval_stmt t r h (SCall x n y zs) OK s j \<Longrightarrow>
   gget r y = Some (Iot l) \<Longrightarrow> lookup_list r zs = Some xs \<Longrightarrow> reachable_vals h (Iot l # xs) i \<Longrightarrow>
   gget h i = Some (Obj (q,c) vs) \<Longrightarrow> gget j i = Some (Obj (q,c) ws) \<Longrightarrow>
   gget vs f = gget ws f"
  by (meson transitive_state_preservation unchanged_end)

end
