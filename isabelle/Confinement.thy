theory Confinement imports Examples begin

definition confined where "confined Q (b::nat) i \<longleftrightarrow> Q i \<or> b \<le> i"
definition raw_edge where
  "raw_edge h i j \<longleftrightarrow> (\<exists>u f. gget h i = Some u \<and> gget (fields_map u) f = Some (Iot j))"
definition inside where
  "inside Q b r \<longleftrightarrow> (\<forall>x i. gget r x = Some (Iot i) \<longrightarrow> confined Q b i)"
definition closed_state where
  "closed_state Q b r h \<longleftrightarrow> inside Q b r \<and> (\<forall>i j. confined Q b i \<longrightarrow> raw_edge h i j \<longrightarrow> confined Q b j)"

lemma wf_config_value_dom:
  "config t g r h \<Longrightarrow> gget r x = Some (Iot i) \<Longrightarrow> i < length h"
proof -
  assume w: "config t g r h" and e: "gget r x = Some (Iot i)"
  have env: "list_all (valid_value h) r" using w unfolding config_def wf_renv_def by blast
  show ?thesis using Forall_nth_error[OF env e] by (auto simp: valid_value_def gget_def split: if_splits)
qed
lemma wf_raw_edge_target_dom:
  assumes w: "wf_heap t h" and e: "raw_edge h i j"
  shows "j < length h"
proof -
  obtain u f where u: "gget h i = Some u" and f: "gget (fields_map u) f = Some (Iot j)"
    using e unfolding raw_edge_def by blast
  have obj: "wf_obj t h i" using w gget_dom[OF u] unfolding wf_heap_def by blast
  obtain fs where ok: "list_all2 (slot_ok t h (fst (rt_type u))) (fields_map u) fs"
    using obj by (auto simp: wf_obj_def u)
  obtain a where a: "gget fs f = Some a" using gget_Some gget_dom[OF f] list_all2_lengthD[OF ok] by metis
  show ?thesis using Forall2_nth_error[OF ok f a]
    by (auto simp: slot_ok_def r_type_def dest: gget_dom)
qed

lemma initial_state_is_confined:
  assumes w: "config t g r h"
  shows "closed_state (initial_reachable h r) (length h) r h"
proof -
  have edges: "\<And>i j. raw_edge h i j \<Longrightarrow> heap_edge h i j"
    using wf_raw_edge_target_dom[of t h] w unfolding config_def heap_edge_def raw_edge_def by blast
  have dom: "\<And>i j. raw_edge h i j \<Longrightarrow> i < length h"
    unfolding raw_edge_def by (blast dest: gget_dom)
  show ?thesis unfolding closed_state_def inside_def confined_def initial_reachable_def
    apply (intro conjI allI impI)
    apply (blast intro: r_self dest: wf_config_value_dom[OF w])
    by (metis dom edges leD r_chain r_step)
qed
lemma eval_expr_preserves_confinement:
  "closed_state Q b r h \<Longrightarrow> eval_expr t r h e (Iot l) OK r h \<Longrightarrow> confined Q b l"
  unfolding closed_state_def inside_def raw_edge_def by (erule eval_expr.cases) blast+
lemma raw_edge_after_update:
  "gget h x = Some u \<Longrightarrow> raw_edge (update_field h x f v) i j \<Longrightarrow>
   raw_edge h i j \<or> (i = x \<and> v = Iot j)"
proof -
  assume x: "gget h x = Some u" and e: "raw_edge (update_field h x f v) i j"
  obtain d n where d: "gget (update_field h x f v) i = Some d" and n: "gget (fields_map d) n = Some (Iot j)"
    using e unfolding raw_edge_def by blast
  show ?thesis
  proof (cases "i=x")
    case False
    have "gget h i = Some d" using d False by (simp add: update_field_def x update_diff)
    then show ?thesis using n unfolding raw_edge_def by blast
  next
    case True
    have eq: "d = Obj (rt_type u) ((fields_map u)[f := v])"
      using d by (simp add: True update_field_def x update_same[OF gget_dom[OF x]])
    show ?thesis
    proof (cases "f=n")
      case True
      then have "v = Iot j" using n by (auto simp: eq gget_def nth_list_update split: if_splits)
      then show ?thesis using \<open>i=x\<close> by simp
    next
      case False
      have "gget (fields_map u) n = Some (Iot j)" using n False by (simp add: eq update_diff)
      then show ?thesis using x True unfolding raw_edge_def by blast
    qed
  qed
qed
lemma raw_edge_after_append:
  "raw_edge (h @ [u]) i j \<Longrightarrow> raw_edge h i j \<or> (i = length h \<and> (\<exists>f. gget (fields_map u) f = Some (Iot j)))"
  by (auto simp: raw_edge_def gget_def nth_append split: if_splits)
lemma env_confined_lookup_list:
  "inside Q b r \<Longrightarrow> lookup_list r xs = Some vs \<Longrightarrow> gget vs i = Some (Iot l) \<Longrightarrow> confined Q b l"
proof -
  have sub: "lookup_list r xs = Some vs \<Longrightarrow> set vs \<subseteq> set r"
    by (induction xs arbitrary: vs) (auto simp: gget_def split: option.splits if_splits)
  have mem: "\<And>v. v \<in> set r \<Longrightarrow> \<exists>n. gget r n = Some v"
    by (auto simp: in_set_conv_nth gget_def)
  assume env: "inside Q b r" and xs: "lookup_list r xs = Some vs" and get: "gget vs i = Some (Iot l)"
  have "Iot l \<in> set vs" using get by (auto simp: gget_def in_set_conv_nth split: if_splits)
  then have "Iot l \<in> set r" using sub[OF xs] by blast
  then show "confined Q b l" using env mem[of "Iot l"] unfolding inside_def by blast
qed
lemma env_confined_update:
  "inside Q b r \<Longrightarrow> (case v of Null_a \<Rightarrow> True | Iot l \<Rightarrow> confined Q b l) \<Longrightarrow> inside Q b (r[x := v])"
  unfolding inside_def by (intro allI impI; cases v; auto split: if_splits; metis update_same update_diff gget_dom length_list_update option.inject pvalue.distinct pvalue.inject)

lemma inside_set: "inside Q b r \<longleftrightarrow> (\<forall>i. Iot i \<in> set r \<longrightarrow> confined Q b i)"
  by (auto simp: inside_def in_set_conv_nth gget_def split: if_splits)
lemma call_closed:
  assumes w: "closed_state Q b r h" and i: "gget r y = Some (Iot l)" and xs: "lookup_list r ns = Some vs"
  shows "closed_state Q b (Iot l # vs) h"
proof -
  have env: "inside Q b r" using w unfolding closed_state_def by blast
  have "inside Q b vs" unfolding inside_def using env_confined_lookup_list[OF env xs] by blast
  moreover have "confined Q b l" using env i unfolding inside_def by blast
  ultimately show ?thesis using w by (auto simp: closed_state_def inside_set)
qed
lemma ret_closed:
  "closed_state Q b r h \<Longrightarrow> closed_state Q b s j \<Longrightarrow> gget s n = Some v \<Longrightarrow> closed_state Q b (r[x := v]) j"
proof -
  assume a: "closed_state Q b r h" and d: "closed_state Q b s j" and get: "gget s n = Some v"
  have e: "inside Q b r" and f: "inside Q b s" using a d unfolding closed_state_def by auto
  have val: "case v of Null_a \<Rightarrow> True | Iot l \<Rightarrow> confined Q b l"
    using f get unfolding inside_def by (cases v; simp; blast)
  show ?thesis using env_confined_update[OF e val, where x=x] d unfolding closed_state_def by blast
qed
lemma assign_closed:
  "closed_state Q b r h \<Longrightarrow> eval_expr t r h e v OK r h \<Longrightarrow> closed_state Q b (r[x := v]) h"
  by (cases v; auto simp: closed_state_def intro!: env_confined_update; meson closed_state_def eval_expr_preserves_confinement)
lemma write_closed:
  "closed_state Q b r h \<Longrightarrow> gget h i = Some u \<Longrightarrow> gget r y = Some v \<Longrightarrow> closed_state Q b r (update_field h i f v)"
  unfolding closed_state_def inside_def by (blast dest: raw_edge_after_update)
lemma new_closed:
  assumes w: "closed_state Q b r h" and xs: "lookup_list r ns = Some vs" and b: "b \<le> length h"
  shows "closed_state Q b (r[x := Iot (length h)]) (h @ [Obj a vs])"
proof -
  have env: "inside Q b r" using w unfolding closed_state_def by blast
  have fresh: "inside Q b (r[x := Iot (length h)])"
    by (rule env_confined_update[OF env]) (simp add: confined_def b)
  show ?thesis using w fresh env_confined_lookup_list[OF env xs] unfolding closed_state_def
    by (auto dest!: raw_edge_after_append; blast)
qed

lemma eval_stmt_preserves_confinement:
  assumes "b \<le> length h" "closed_state Q b r h" "eval_stmt t r h a k s j"
  shows "closed_state Q b s j" using assms(3,1,2)
proof (induction rule: eval_stmt.induct)
  case ev_local
  then show ?case by (auto simp: closed_state_def inside_set)
next
  case ev_assign
  then show ?case by (meson assign_closed)
next
  case ev_write
  then show ?case by (meson write_closed)
next
  case ev_new
  then show ?case by (meson new_closed)
next
  case ev_call
  then show ?case by (meson call_closed ret_closed)
next
  case ev_call_error
  then show ?case by (meson call_closed)
next
  case ev_seq
  then show ?case by (meson heap_grows order_trans)
qed auto

lemma outside_unchanged:
  assumes out: "\<not> confined Q b l"
  shows "eval_stmt t r h a k s j \<Longrightarrow> b \<le> length h \<Longrightarrow> closed_state Q b r h \<Longrightarrow> gget j l = gget h l"
proof (induction rule: eval_stmt.induct)
  case (ev_write r x i h u f old a y v)
  have neq: "i \<noteq> l" using ev_write.hyps(1) ev_write.prems(2) out unfolding closed_state_def inside_def by blast
  show ?case by (simp add: update_field_def ev_write.hyps(2) update_diff[OF neq])
next
  case ev_new
  then show ?case using out unfolding confined_def by (auto intro: gget_last2)
next
  case ev_call
  then show ?case by (meson call_closed)
next
  case ev_call_error
  then show ?case by (meson call_closed)
next
  case ev_seq
  then show ?case by (metis eval_stmt_preserves_confinement heap_grows order_trans)
qed auto

lemma confined_eval_preserves_old_object:
  "b \<le> length h \<Longrightarrow> closed_state Q b r h \<Longrightarrow> eval_stmt t r h a OK s j \<Longrightarrow>
   gget h l = Some (Obj u vs) \<Longrightarrow> gget j l = Some (Obj u ws) \<Longrightarrow> l < b \<Longrightarrow> \<not> Q l \<Longrightarrow> vs = ws"
  by (metis outside_unchanged confined_def leD option.inject obj.inject)
lemma eval_preserves_old_unreachable_object:
  "config t g r h \<Longrightarrow> eval_stmt t r h a OK s j \<Longrightarrow> gget h l = Some (Obj u vs) \<Longrightarrow>
   gget j l = Some (Obj u ws) \<Longrightarrow> \<not> initial_reachable h r l \<Longrightarrow> vs = ws"
  by (meson confined_eval_preserves_old_object initial_state_is_confined gget_dom order_refl)

definition env_respects where
  "env_respects P g r \<longleftrightarrow> (\<forall>x i a. gget g x = Some a \<longrightarrow> gget r x = Some (Iot i) \<longrightarrow> P i \<longrightarrow>
    fst a \<in> {ROQ,LostQ,RDMQ,ImmQ})"
lemma extract_receiver_from_wf_config:
  "config t g r h \<Longrightarrow> \<exists>i k. this_loc r = Some i \<and> i < length h \<and> r_muttype h i = Some k"
  by (frule config_context, unfold config_def wf_renv_def, metis option.inject)
lemma subtype_safe_implies_safe:
  "qualified_type_subtype t a d \<Longrightarrow> fst a \<in> {ROQ,LostQ,RDMQ,ImmQ} \<Longrightarrow> fst d \<in> {ROQ,LostQ,RDMQ,ImmQ}"
  by (auto dest: qualified_type_subtype_q_subtype simp: qsub_def)
lemma reachable_dom: "reachable h i j \<Longrightarrow> j < length h"
  by (induction rule: reachable.induct) (auto dest: heap_edge_target_dom)
lemma confinement_from_all_readonly_env:
  "config t g r h \<Longrightarrow> (\<And>x a. gget g x = Some a \<Longrightarrow> fst a \<in> {ROQ,LostQ,RDMQ,ImmQ}) \<Longrightarrow>
    env_respects (initial_reachable h r) g r"
  unfolding env_respects_def by blast
lemma runtime_getObj_app_left_equal:
  "l < length h \<Longrightarrow> gget h l = gget (h @ [u]) l"
  by (simp add: gget_last2)
lemma reachable_locations_from_initial_env_dom:
  "initial_reachable h r i \<Longrightarrow> i < length h"
  unfolding initial_reachable_def by (blast dest: reachable_dom)

end
