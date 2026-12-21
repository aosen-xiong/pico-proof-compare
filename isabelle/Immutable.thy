theory Immutable imports Soundness begin

definition protected_field where
  "protected_field t c n \<longleftrightarrow> sf_assignability_rel t c n Final \<or> sf_assignability_rel t c n RDA"
definition unchanged where
  "unchanged j i a vs n \<longleftrightarrow> (\<exists>ws. gget j i = Some (Obj a ws) \<and> gget vs n = gget ws n)"
lemma same_heap: "gget h i = Some (Obj a vs) \<Longrightarrow> unchanged h i a vs n"
  unfolding unchanged_def by blast
lemma same_append: "gget h i = Some (Obj a vs) \<Longrightarrow> unchanged (h @ [d]) i a vs n"
  unfolding unchanged_def by (metis runtime_getObj_app_left gget_dom)
lemma same_other:
  "gget h i = Some (Obj a vs) \<Longrightarrow> (i = l \<longrightarrow> n \<noteq> f) \<Longrightarrow> unchanged (update_field h l f v) i a vs n"
  by (cases "i = l"; auto simp: unchanged_def update_field_def gget_def nth_list_update split: if_splits)

lemma immutable_step:
  assumes w: "config t g r h" and ht: "stmt_typing t g m (SFldWrite x f y) z"
    and rx: "gget r x = Some (Iot l)" and u: "gget h l = Some d"
    and rf: "sf_assignability_rel t (snd (rt_type d)) f a"
    and ok: "vpa_assignability (runtime_q_of (fst (rt_type d))) a = Assignable"
    and start: "gget h i = Some (Obj (Imm_r,c) vs)"
    and guard: "protected_field t c n \<or> strict_scope m"
  shows "unchanged (update_field h l f v) i (Imm_r,c) vs n"
proof (rule same_other[OF start], intro impI notI)
  assume i: "i = l" and n: "n = f"
  have eq: "d = Obj (Imm_r,c) vs" using start u i by simp
  have aa: "a = Assignable" using ok by (cases a; simp add: eq vpa_defs)
  have "sf_assignability_rel t c n Assignable" using rf by (simp add: n eq aa)
  then have strict: "strict_scope m" using guard unfolding protected_field_def
    by (metis sf_assignability_deterministic_rel assignability.distinct)
  obtain b k where gx: "gget g x = Some b" and k: "slot_view m (fst b) k = Assignable"
    using ht by (cases rule: stmt_typing.cases) auto
  have mut: "fst b = MutQ" using strict k by (auto simp: slot_view_def vpa_defs split: if_splits)
  obtain q where env: "list_all2 (typed_value t h q) r g" using config_context[OF w] by blast
  show False using Forall2_nth_error[OF env rx gx] by (simp add: typed_value_def wf_r_typable_def
    r_type_def u eq mut context_ok_def vpa_defs)
qed

lemma runtime_scope:
  assumes w: "config t g r h" and ht: "stmt_typing t g m (SCall x n y zs) z"
    and ry: "gget r y = Some (Iot i)" and c: "r_basetype h i = Some e" and d: "find_method t e n u"
  shows "scope_sub (mscope (msignature u)) m"
  using ht by (cases rule: stmt_typing.cases) (metis runtime_call_scope_eq[OF w _ ry c d])

lemma keep_imm:
  "eval_stmt t r h a k s j \<Longrightarrow> k = OK \<Longrightarrow> config t g r h \<Longrightarrow> stmt_typing t g m a z \<Longrightarrow>
   gget h i = Some (Obj (Imm_r,c) vs) \<Longrightarrow> protected_field t c n \<or> strict_scope m \<Longrightarrow>
   unchanged j i (Imm_r,c) vs n"
proof (induction arbitrary: g m z vs rule: eval_stmt.induct)
  case ev_write
  then show ?case by (meson immutable_step)
next
  case ev_new
  then show ?case by (meson same_append)
next
  case ev_call
  note ctx = ev_call.prems(2,3) ev_call.hyps(1,2,3)
  note sc = runtime_scope[OF ctx]
  show ?case using ev_call.IH ev_call.prems typed_call_has_wf_callee_frame[OF ctx ev_call.hyps(4)]
    concrete_assignability_submethod[OF _ sc] by blast
next
  case (ev_seq r h a s j b k u l)
  obtain y where t1: "stmt_typing t g m a y" and t2: "stmt_typing t y m b z"
    using ev_seq.prems(3) by (elim seq_typed) blast
  have w: "config t y s j" by (rule preservation_pico[OF ev_seq.prems(2) t1 ev_seq.hyps(1)])
  have first: "unchanged j i (Imm_r,c) vs n"
    by (rule ev_seq.IH(1)[OF refl ev_seq.prems(2) t1 ev_seq.prems(4,5)])
  show ?case using ev_seq.IH(2)[OF ev_seq.prems(1) w t2] first ev_seq.prems(5)
    unfolding unchanged_def by metis
qed (auto intro: same_heap)

lemma shallow_abstract_immutability:
  "gget h i = Some (Obj (Imm_r,c) vs) \<Longrightarrow> config t g r h \<Longrightarrow> stmt_typing t g m a z \<Longrightarrow> eval_stmt t r h a OK s j \<Longrightarrow>
   sf_assignability_rel t c n Final \<or> sf_assignability_rel t c n RDA \<or> strict_scope m \<Longrightarrow>
   unchanged j i (Imm_r,c) vs n"
  by (meson keep_imm protected_field_def)
lemma unchanged_end:
  "unchanged j i a vs n \<Longrightarrow> gget j i = Some (Obj a ws) \<Longrightarrow> gget vs n = gget ws n"
  unfolding unchanged_def by auto
lemma shallow_abstract_immutability_with_end:
  "gget h i = Some (Obj (Imm_r,c) vs) \<Longrightarrow> config t g r h \<Longrightarrow> stmt_typing t g m a z \<Longrightarrow> eval_stmt t r h a OK s j \<Longrightarrow>
   gget j i = Some (Obj (Imm_r,c) ws) \<Longrightarrow> sf_assignability_rel t c n Final \<or> sf_assignability_rel t c n RDA \<or> strict_scope m \<Longrightarrow>
   gget vs n = gget ws n"
  by (meson shallow_abstract_immutability unchanged_end)

lemma imm_step_preserves_imm:
  assumes w: "config t g r h" and start: "gget h i = Some (Obj (Imm_r,c) vs)" and "j < length h"
    and edge: "gget vs n = Some (Iot j)" and qual: "sf_mutability_rel t c n RDM_f \<or> sf_mutability_rel t c n Imm_f"
  shows "\<exists>e ws. gget h j = Some (Obj (Imm_r,e) ws)"
proof -
  have obj: "wf_obj t h i" using w gget_dom[OF start] unfolding config_def wf_heap_def by blast
  obtain fs where fs: "collect_fields t c fs" "list_all2 (slot_ok t h Imm_r) vs fs"
    using obj by (auto simp: wf_obj_def start)
  obtain f where f: "field_lookup t c n f" "mutability (ftype f) \<in> {RDM_f,Imm_f}"
    using qual unfolding sf_mutability_rel_def by blast
  have get: "gget fs n = Some f" using fs(1) f(1) unfolding field_lookup_def
    by (metis collect_fields_deterministic_rel)
  obtain d xs where d: "gget h j = Some (Obj d xs)" using runtime_getObj_Some assms(3) by blast
  have "fst d = Imm_r" using Forall2_nth_error[OF fs(2) edge get] f(2)
    by (cases "fst d"; auto simp: slot_ok_def heap_ok_def r_type_def d vpa_defs)
  then show ?thesis using d by (cases d) auto
qed

lemma reachable_abs_from_imm_points_to_imm:
  assumes w: "config t g r h" and start: "gget h i = Some (Obj (Imm_r,c) vs)" and reach: "reachable_abs t h i j"
  shows "\<exists>e ws. gget h j = Some (Obj (Imm_r,e) ws)"
  using reach start by (induction arbitrary: c vs rule: reachable_abs.induct)
    (metis imm_step_preserves_imm[OF w] option.inject obj.inject prod.inject)+
lemmas protected_locset_all_imm = reachable_abs_from_imm_points_to_imm
lemma abstract_state_preservation:
  "gget h i = Some (Obj (Imm_r,c) vs) \<Longrightarrow> reachable_abs t h i l \<Longrightarrow> config t g r h \<Longrightarrow> stmt_typing t g m a z \<Longrightarrow>
    eval_stmt t r h a OK s j \<Longrightarrow> gget h l = Some (Obj (q,e) xs) \<Longrightarrow>
    sf_assignability_rel t e n Final \<or> sf_assignability_rel t e n RDA \<Longrightarrow> unchanged j l (q,e) xs n"
  by (frule (2) protected_locset_all_imm, auto intro: shallow_abstract_immutability)
lemma abstract_state_preservation_with_end:
  "gget h i = Some (Obj (Imm_r,c) vs) \<Longrightarrow> reachable_abs t h i l \<Longrightarrow> config t g r h \<Longrightarrow> stmt_typing t g m a z \<Longrightarrow>
    eval_stmt t r h a OK s j \<Longrightarrow> gget h l = Some (Obj (q,e) xs) \<Longrightarrow> gget j l = Some (Obj (q,e) ys) \<Longrightarrow>
    sf_assignability_rel t e n Final \<or> sf_assignability_rel t e n RDA \<Longrightarrow> gget xs n = gget ys n"
  by (meson abstract_state_preservation unchanged_end)
lemma concrete_state_preservation:
  "gget h i = Some (Obj (Imm_r,c) vs) \<Longrightarrow> reachable_abs t h i l \<Longrightarrow> config t g r h \<Longrightarrow> stmt_typing t g ConcreteState a z \<Longrightarrow>
    eval_stmt t r h a OK s j \<Longrightarrow> gget h l = Some (Obj (q,e) xs) \<Longrightarrow> unchanged j l (q,e) xs n"
  by (frule (2) protected_locset_all_imm, auto intro: shallow_abstract_immutability simp: strict_scope_def)

end
