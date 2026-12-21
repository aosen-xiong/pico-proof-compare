theory Runtime imports Dispatch begin

fun this_loc where
  "this_loc (Iot i # xs) = Some i"
| "this_loc _ = None"
lemma get_this_var_mapping_app_null_last: "this_loc (vs @ [Null_a]) = this_loc vs"
  by (cases vs rule: this_loc.cases) simp_all
lemmas get_this_var_mapping_update_vars_app_null = get_this_var_mapping_app_null_last

definition r_type where "r_type h i = map_option rt_type (gget h i)"
definition r_muttype where "r_muttype h i = map_option fst (r_type h i)"
definition r_basetype where "r_basetype h i = map_option snd (r_type h i)"
definition update_field where
  "update_field h i f v = (case gget h i of None \<Rightarrow> h
   | Some u \<Rightarrow> h[i := Obj (rt_type u) ((fields_map u)[f := v])])"
lemma update_field_length: "length (update_field h i f v) = length h"
  by (simp add: update_field_def split: option.splits)
definition wf_rtypeuse where
  "wf_rtypeuse t q c \<longleftrightarrow> c < length t \<and>
    (\<exists>b. class_bound t c = Some b \<and> (b = RDM_c \<or> bound_q_of b = runtime_q_of q))"
definition context_ok where
  "context_ok r q k \<longleftrightarrow> vpa_mutability_runtime k q \<in> {runtime_q_of r,ROQ,LostQ}"
definition heap_ok where "heap_ok r q \<longleftrightarrow> q \<in> {runtime_q_of r,ROQ}"
definition slot_ok where
  "slot_ok t h q v f \<longleftrightarrow> (case v of Null_a \<Rightarrow> True | Iot i \<Rightarrow>
    \<exists>a. r_type h i = Some a \<and> base_subtype t (snd a) (f_base_type (ftype f)) \<and>
      heap_ok (fst a) (vpa_mutability_rec_fld q (mutability (ftype f))))"
definition wf_obj where
  "wf_obj t h i \<longleftrightarrow> (\<exists>u fs. gget h i = Some u \<and> wf_rtypeuse t (fst (rt_type u)) (snd (rt_type u)) \<and>
    collect_fields t (snd (rt_type u)) fs \<and> length (fields_map u) = length fs \<and>
    list_all2 (slot_ok t h (fst (rt_type u))) (fields_map u) fs)"
definition wf_heap where "wf_heap t h \<longleftrightarrow> (\<forall>i < length h. wf_obj t h i)"
definition valid_value where
  "valid_value h v \<longleftrightarrow> (case v of Null_a \<Rightarrow> True | Iot i \<Rightarrow> gget (h::pheap) i \<noteq> None)"
definition wf_renv where
  "wf_renv (t::class_table) r h \<longleftrightarrow> 0 < length r \<and> (\<exists>i. this_loc r = Some i \<and> i < length h) \<and>
    list_all (valid_value h) r"
definition wf_r_typable where
  "wf_r_typable t h i a k \<longleftrightarrow> (\<exists>b. r_type h i = Some b \<and> base_subtype t (snd b) (snd a) \<and>
    context_ok (fst b) (fst a) k)"
definition typed_value where
  "typed_value t h k v a \<longleftrightarrow> (case v of Null_a \<Rightarrow> True | Iot i \<Rightarrow> wf_r_typable t h i a k)"
definition config where
  "config t g r h \<longleftrightarrow> wf_class_table t \<and> wf_heap t h \<and> wf_renv t r h \<and> wf_senv t g \<and>
    length g = length r \<and> (\<forall>i k. this_loc r = Some i \<longrightarrow> r_muttype h i = Some k \<longrightarrow>
    list_all2 (typed_value t h k) r g)"

lemma qualifier_typable_subtype:
  "qualified_type_subtype t a b \<Longrightarrow> context_ok r (fst a) k \<Longrightarrow> context_ok r (fst b) k"
  by (drule qualified_type_subtype_q_subtype, cases r; auto simp: context_ok_def qsub_def vpa_defs)
lemma wf_r_typable_subtype:
  "wf_heap t h \<Longrightarrow> wf_r_typable t h i a k \<Longrightarrow> qualified_type_subtype t a b \<Longrightarrow> wf_r_typable t h i b k"
  unfolding wf_r_typable_def by (meson base_trans qualified_type_subtype_base_subtype qualifier_typable_subtype)
lemma get_this_qualified_type_nth_error:
  "(case (s::s_env) of [] \<Rightarrow> None | x # xs \<Rightarrow> Some x) = Some a \<Longrightarrow> gget s 0 = Some a"
  by (cases s) (auto simp: gget_def)
lemma get_this_var_mapping_runtime_getVal:
  "this_loc r = Some i \<Longrightarrow> gget r 0 = Some (Iot i)"
  by (cases r rule: this_loc.cases) (simp_all add: gget_def)
lemma vpa_mutability_tt_sctype_abstract_state:
  "snd (vpa_mutability_tt_abstract_state a b) = snd b"
  by (simp add: vpa_mutability_tt_abstract_state_def)
lemma vpa_mutability_tt_sctype_readonly_state:
  "snd (vpa_mutability_tt_readonly_state a b) = snd b"
  by (simp add: vpa_mutability_tt_readonly_state_def)
lemmas Forall2_nth_error_prop = Forall2_nth_error
lemmas nth_error_update_neq = update_diff
lemmas Forall2_length = list_all2_lengthD
lemmas heap_extension_preserves_objects = gget_last2[where 'a=obj]
lemma runtime_lookup_list_preserves_length:
  "lookup_list (r::r_env) xs = Some vs \<Longrightarrow> length vs = length xs"
  by (induction xs arbitrary: vs) (auto split: option.splits)
lemma lookup_pairs:
  "list_all2 P r s \<Longrightarrow> lookup_list s xs = Some ts \<Longrightarrow> lookup_list r xs = Some vs \<Longrightarrow> list_all2 P vs ts"
  by (induction xs arbitrary: ts vs) (auto split: option.splits intro: Forall2_nth_error)
lemma runtime_lookup_list_preserves_typing:
  "this_loc r = Some i \<Longrightarrow> r_muttype h i = Some k \<Longrightarrow> config t g r h \<Longrightarrow>
   lookup_list g xs = Some ts \<Longrightarrow> lookup_list r xs = Some vs \<Longrightarrow> list_all2 (typed_value t h k) vs ts"
  unfolding config_def by (blast intro: lookup_pairs)
lemma runtime_lookup_list_preserves_wf_values:
  "wf_renv t r h \<Longrightarrow> lookup_list r xs = Some vs \<Longrightarrow> list_all (valid_value h) vs"
  unfolding wf_renv_def by (induction xs arbitrary: vs) (auto split: option.splits intro: Forall_nth_error)

datatype outcome = OK | NPE | MUTATIONEXP
inductive eval_expr :: "class_table \<Rightarrow> r_env \<Rightarrow> pheap \<Rightarrow> expr \<Rightarrow> pvalue \<Rightarrow> outcome \<Rightarrow> r_env \<Rightarrow> pheap \<Rightarrow> bool" for t r h where
  null: "eval_expr t r h ENull Null_a OK r h"
| var: "gget r x = Some v \<Longrightarrow> eval_expr t r h (EVar x) v OK r h"
| read_slot: "gget r x = Some (Iot i) \<Longrightarrow> gget h i = Some u \<Longrightarrow> gget (fields_map u) f = Some v \<Longrightarrow>
    eval_expr t r h (EField x f) v OK r h"
| read_null: "gget r x = Some Null_a \<Longrightarrow> eval_expr t r h (EField x f) Null_a NPE r h"

lemma eval_expr_deterministic:
  "eval_expr t r h e a k s j \<Longrightarrow> eval_expr t r h e b l u m \<Longrightarrow> a = b \<and> k = l \<and> s = u \<and> j = m"
  by (erule eval_expr.cases; erule eval_expr.cases; clarsimp)

lemma read_qualifier:
  "context_ok q a k \<Longrightarrow> heap_ok z (vpa_mutability_rec_fld q (mutability (ftype f))) \<Longrightarrow>
   context_ok z (fst (field_view s a f)) k"
  by (cases "mutability (ftype f)"; cases q; cases k;
      auto simp: field_view_def context_ok_def heap_ok_def vpa_defs split: if_splits)

lemma typed_read:
  assumes w: "wf_heap t h" and r: "typed_value t h k (Iot i) a"
    and u: "gget h i = Some d" and f: "field_lookup t (snd a) n b"
    and v: "gget (fields_map d) n = Some x"
  shows "typed_value t h k x (field_view s (fst a) b)"
proof -
  have sub: "base_subtype t (snd (rt_type d)) (snd a)" and q: "context_ok (fst (rt_type d)) (fst a) k"
    using r by (simp_all add: typed_value_def wf_r_typable_def r_type_def u)
  obtain fs where fs: "collect_fields t (snd (rt_type d)) fs"
    "list_all2 (slot_ok t h (fst (rt_type d))) (fields_map d) fs"
    using w gget_dom[OF u] unfolding wf_heap_def wf_obj_def by (metis u option.inject)
  have slot: "gget fs n = Some b"
    using field_inheritance_subtyping[OF sub f] fs(1)
    unfolding field_lookup_def by (metis collect_fields_deterministic_rel)
  have sc: "snd (field_view s (fst a) b) = f_base_type (ftype b)" by (simp add: field_view_def)
  show ?thesis using Forall2_nth_error[OF fs(2) v slot] q
    by (cases x; simp only: slot_ok_def typed_value_def wf_r_typable_def;
        auto simp: sc intro: read_qualifier)
qed

lemma expr_eval_preservation:
  assumes loc: "this_loc r = Some i" and mut: "r_muttype h i = Some k"
    and w: "config t g r h" and ht: "expr_has_type t g s e a"
    and hev: "eval_expr t r h e v OK u j"
  shows "typed_value t h k v a"
proof -
  have heap: "wf_heap t h" and env: "list_all2 (typed_value t h k) r g"
    using w loc mut unfolding config_def by blast+
  have null_ok: "typed_value t h k Null_a a" for a by (simp add: typed_value_def)
  show ?thesis
    apply (insert ht hev)
    apply (erule expr_has_type.cases; erule eval_expr.cases)
    by (auto intro: null_ok typed_read[OF heap] Forall2_nth_error[OF env])
qed

end
