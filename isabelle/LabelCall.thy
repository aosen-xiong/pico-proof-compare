theory LabelCall imports LabelHeap begin

lemma frozen:
  "graph_ok P L t h \<Longrightarrow> r_muttype h i = Some Imm_r \<Longrightarrow> L i = lo P"
  by (auto simp: graph_ok_def r_muttype_def r_type_def; metis obj.exhaust obj.sel(1))
lemma call_ctx:
  "graph_ok P L t h \<Longrightarrow> ctx_ok (enter P (L i)) (Iot i # vs) h"
  by (auto simp: ctx_ok_def enter_def intro: frozen)
lemma imm_tag:
  assumes w: "config t g r h" and graph: "graph_ok P L t h" and a: "gget g x = Some b"
    and rx: "gget r x = Some (Iot i)" and imm: "fst b = ImmQ"
  shows "L i = lo P"
proof -
  obtain k q c where v: "r_type h i = Some (q,c)" "context_ok q (fst b) k"
    using wf_config_variable_typable[OF w a rx] unfolding wf_r_typable_def by auto
  have "q=Imm_r" using v(2) by (cases q; simp add: context_ok_def imm vpa_defs)
  then show ?thesis by (intro frozen[OF graph]) (simp add: r_muttype_def v(1))
qed

lemma arg_same:
  "tag P x a \<Longrightarrow> tag P (vpa_mutability_qq_readonly_state x q) b \<Longrightarrow>
   vpa_mutability_qq_readonly_state x q \<noteq> LostQ \<Longrightarrow> q \<in> {RDMQ,BotQ} \<Longrightarrow> b=a"
  by (cases x; auto simp: vpa_defs)
lemma indexed_pair:
  "list_all2 R xs ys \<Longrightarrow> gget xs i = Some a \<Longrightarrow> \<exists>b. gget ys i = Some b \<and> R a b"
  by (auto simp: list_all2_conv_all_nth gget_def split: if_splits)
lemma arg_label:
  assumes safe: "readonly_scope m" and rec: "tag P (fst a) (L i)" and ref: "refines t u v"
    and marks: "list_all2 (marked P L) vs ts"
    and args: "list_all2 (\<lambda>x b. qualified_type_subtype t x (call_view m a b)) ts (mparams v)"
    and ty: "gget (mparams u) f = Some d" and get: "gget vs f = Some (Iot j)" and dep: "fst d = RDMQ"
  shows "L j = L i"
proof -
  obtain x where x: "gget ts f = Some x" "marked P L (Iot j) x" using indexed_pair[OF marks get] by blast
  obtain b where b: "gget (mparams v) f = Some b" "qualified_type_subtype t x (call_view m a b)"
    using indexed_pair[OF args x(1)] by blast
  have k: "fst b \<in> {RDMQ,BotQ}" by (rule method_signature_refinement_parameter_rdm_or_bot[OF ref ty b(1)]) (simp add: dep)
  have y: "tag P (fst x) (L j)" using x(2) by (simp add: marked_def)
  show ?thesis using tag_sub[OF y qualified_type_subtype_q_subtype[OF b(2)]]
    by (simp add: call_view_def safe vpa_mutability_tt_readonly_state_def; blast intro: arg_same[OF rec _ _ k])
qed

lemma enter_env:
  assumes w: "config t g r h" and graph: "graph_ok P L t h" and env: "vars_ok P L g r"
    and safe: "readonly_scope m" and ht: "stmt_typing t g m (SCall x n y zs) z"
    and ry: "gget r y = Some (Iot i)" and c: "r_basetype h i = Some e"
    and d: "find_method t e n u" and vs: "lookup_list r zs = Some xs"
  shows "vars_ok (enter P (L i)) (Suc \<circ> L) (initial_env (msignature u)) (Iot i # xs)"
proof (unfold vars_ok_def, intro allI impI)
  fix f j b
  assume ty: "gget (initial_env (msignature u)) f = Some b" and get: "gget (Iot i # xs) f = Some (Iot j)"
  have safeq: "fst b \<in> {ROQ,LostQ,RDMQ,ImmQ}"
    by (rule Forall_nth_error[OF typed_safe_call_runtime_no_mutable_roots[OF w ht safe ry c d, unfolded no_mutable_roots_def] ty])
  have imm: "fst b = ImmQ \<Longrightarrow> L j = lo P" by (rule imm_tag[OF runtime_frame[OF w ht ry c d vs] graph ty get])
  have rdm: "fst b = RDMQ \<Longrightarrow> L j = L i"
  proof -
    assume q: "fst b = RDMQ"
    obtain a l ts where gy: "gget g y = Some a" and gs: "lookup_list g zs = Some ts"
      and stat: "find_method t (snd a) n l"
      and args: "list_all2 (\<lambda>v p. qualified_type_subtype t v (call_view m a p)) ts (mparams (msignature l))"
      using ht by (cases rule: stmt_typing.cases) auto
    note arg = arg_label[OF safe env_tag[OF env gy ry] runtime_call_signature_refines[OF w gy ry c d stat]
      marked_args[OF w env vs gs] args _ _ q]
    have tail: "\<And>x ys n. gget (x # ys) (Suc n) = gget ys n" by (simp add: gget_def)
    show ?thesis using ty get by (cases f; simp only: tail; auto intro: arg simp: gget_def[where i=0])
  qed
  show "tag (enter P (L i)) (fst b) ((Suc \<circ> L) j)" using safeq imm rdm by (auto simp: enter_def)
qed

fun ret_tag where
  "ret_tag P x y MutQ = (y=x)"
| "ret_tag P x y RDMQ = (y=x)"
| "ret_tag P x y ImmQ = (y=lo P)"
| "ret_tag P x y BotQ = False"
| "ret_tag P x y _ = True"
lemma collapse: "tag (enter P x) q y \<Longrightarrow> ret_tag P x (lower x y) q"
  by (cases q; simp add: enter_def)
lemma ret_step:
  "ret_tag P x y a \<Longrightarrow> qsub a (view b q) \<Longrightarrow> (b=Imm_c \<Longrightarrow> x=lo P) \<Longrightarrow> ret_tag P x y q"
  by (cases b; cases q; auto simp: qsub_def vpa_defs)
lemma ret_refine:
  assumes imm: "\<And>d. base_subtype t c d \<Longrightarrow> class_bound t d = Some Imm_c \<Longrightarrow> x = lo P"
  shows "refines t a u \<Longrightarrow> base_subtype t c (snd (mreceiver a)) \<Longrightarrow> ret_tag P x y (result_q a) \<Longrightarrow> ret_tag P x y (result_q u)"
proof (induction rule: refines.induct)
  case (overrides a b u)
  have sub: "qualified_type_subtype t (mret a) (adapt b (mret u))" using overrides.hyps unfolding compatible_def by blast
  have qs: "qsub (result_q a) (view b (result_q u))" using qualified_type_subtype_q_subtype[OF sub] by (simp add: adapt_def)
  show ?case by (rule ret_step[OF overrides.prems(2) qs]) (metis imm overrides.prems(1) overrides.hyps(1))
next
  case (chain a b u)
  have "base_subtype t c (snd (mreceiver b))" using chain.hyps(1) chain.prems(1)
    by (meson base_subtype_domain base_trans method_signature_refinement_receiver_base)
  then show ?case using chain by blast
qed simp
lemma ret_view:
  "tag P p x \<Longrightarrow> ret_tag P x y q \<Longrightarrow> tag P (vpa_mutability_qq_readonly_state p q) y"
  by (cases p; cases q; auto simp: vpa_defs)

lemma imm_bound:
  assumes w: "config t g r h" and graph: "graph_ok P L t h" and c: "r_basetype h i = Some e"
    and sub: "base_subtype t e d" and b: "class_bound t d = Some Imm_c"
  shows "L i = lo P"
proof -
  obtain q vs where get: "gget h i = Some (Obj (q,e) vs)"
    using c unfolding r_basetype_def r_type_def by (auto; metis obj.exhaust obj.sel(1))
  have wt: "wf_class_table t" and obj: "wf_obj t h i" using w gget_dom[OF get] unfolding config_def wf_heap_def by blast+
  have wf: "wf_rtypeuse t q e" using obj by (auto simp: wf_obj_def get)
  have "q=Imm_r" using runtime_qualifier_agrees_with_super_bound[OF wt sub wf b] by (cases q; simp)
  then show ?thesis using get graph unfolding graph_ok_def by blast
qed
lemma lower_keeps:
  "keeps (Suc \<circ> L) h N \<Longrightarrow> keeps L h (lower (L i) \<circ> N)"
  by (simp add: keeps_def)

lemma call_env:
  assumes w: "config t g r h" and graph: "graph_ok P L t h" and env: "vars_ok P L g r"
    and safe: "readonly_scope m" and ht: "stmt_typing t g m (SCall x n y zs) z"
    and ry: "gget r y = Some (Iot i)" and c: "r_basetype h i = Some e"
    and d: "find_method t e n u" and vs: "lookup_list r zs = Some xs"
    and keep: "keeps (Suc \<circ> L) h N" and mark: "marked (enter P (L i)) N v (mret (msignature u))"
  shows "vars_ok P (lower (L i) \<circ> N) z (r[x := v])"
proof -
  obtain a b l where gx: "gget g x = Some a" and gy: "gget g y = Some b" and stat: "find_method t (snd b) n l"
    and sub: "qualified_type_subtype t (call_view m b (mret (msignature l))) a" and z: "z=g"
    using ht by (cases rule: stmt_typing.cases) auto
  note frame = runtime_frame[OF w ht ry c d vs]
  have base: "base_subtype t e (snd (mreceiver (msignature u)))"
    by (rule runtime_value_base_subtype[OF frame _ _ c, where y=0]) (simp_all add: gget_def)
  note ref = runtime_call_signature_refines[OF w gy ry c d stat]
  show ?thesis unfolding z
  proof (rule mark_update[OF lift_env[OF w env lower_keeps[OF keep]] gx mark_sub[OF _ sub]], unfold marked_def, intro allI impI)
    fix j assume eq: "v = Iot j"
    have t: "tag (enter P (L i)) (result_q (msignature u)) (N j)" using mark eq unfolding marked_def by blast
    note res = ret_refine[OF imm_bound[OF w graph c] ref base collapse[OF t]]
    show "tag P (fst (call_view m b (mret (msignature l)))) ((lower (L i) \<circ> N) j)"
      using ret_view[OF env_tag[OF env gy ry] res] by (simp add: safe call_view_def vpa_mutability_tt_readonly_state_def)
  qed
qed

end
