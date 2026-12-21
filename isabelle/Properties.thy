theory Properties imports Reachability begin

lemma method_body_well_typed_by_find:
  "wf_class_table t \<Longrightarrow> c < length t \<Longrightarrow> find_method t c n d \<Longrightarrow>
   \<exists>g. stmt_typing t (initial_env (msignature d)) (mscope (msignature d)) (mbody_stmt (mbody d)) g"
  by (drule (2) method_lookup_in_wellformed_inherited, unfold wf_method_def Let_def, blast)

lemma wf_method_sig_types:
  "wf_method t c d \<Longrightarrow> wf_stypeuse t (recv (msignature d)) (snd (mreceiver (msignature d))) \<and>
    list_all (\<lambda>a. wf_stypeuse t (fst a) (snd a)) (mparams (msignature d))"
  unfolding wf_method_def Let_def by (elim conjE exE, drule stmt_typing_wf_env, simp add: wf_senv_def)
lemma method_sig_wf_receiver_by_find:
  "wf_class_table t \<Longrightarrow> c < length t \<Longrightarrow> find_method t c n d \<Longrightarrow>
    wf_stypeuse t (recv (msignature d)) (snd (mreceiver (msignature d)))"
  by (meson method_lookup_in_wellformed_inherited wf_method_sig_types)
lemma method_sig_wf_parameters_by_find:
  "wf_class_table t \<Longrightarrow> c < length t \<Longrightarrow> find_method t c n d \<Longrightarrow>
    list_all (\<lambda>a. wf_stypeuse t (fst a) (snd a)) (mparams (msignature d))"
  by (drule (2) method_lookup_in_wellformed_inherited, elim exE conjE, drule wf_method_sig_types, blast)
lemma constructor_lookup_wf:
  assumes w: "wf_class_table t" and "c < length t" and k: "constructor_sig_lookup t c = Some b"
  shows "wf_constructor t c b"
proof -
  obtain d where d: "find_class t c = Some d" "ctor (cbody d) = b"
    using k by (auto simp: constructor_def_lookup_def)
  have n: "cname (csig d) = c" by (rule find_class_cname_consistent[OF w d(1)])
  from class_at[OF w d(1)] show ?thesis
    by (cases "parent_class (csig d)"; simp add: wf_class_def Let_def n d(2) wf_constructor_object_def;
        auto simp: wf_constructor_def)
qed
lemma constructor_params_field_count:
  "wf_class_table t \<Longrightarrow> c < length t \<Longrightarrow> constructor_def_lookup t c = Some b \<Longrightarrow>
   a = b \<Longrightarrow> collect_fields t c fs \<Longrightarrow> length (cparams a) = length fs"
  by (drule (2) constructor_lookup_wf, unfold wf_constructor_def, metis collect_fields_deterministic_rel)

lemma heap_grows: "eval_stmt t r h a k s j \<Longrightarrow> length h \<le> length j"
  by (induction rule: eval_stmt.induct) (auto simp: update_field_length intro: order_trans)
lemmas eval_stmt_preserves_heap_domain_simple = heap_grows[where k=OK]
lemma runtime_getObj_app_left:
  "i < length (h::pheap) \<Longrightarrow> gget h i = Some d \<Longrightarrow> gget (h @ [u]) i = Some d"
  by (simp add: heap_extension_preserves_objects)
lemma old_runtime:
  assumes ev: "eval_stmt t r h a k s j" and i: "i < length h"
  shows "r_type j i = r_type h i"
proof -
  obtain c vs where d: "gget h i = Some (Obj c vs)" using runtime_getObj_Some i by blast
  obtain ws where "gget j i = Some (Obj c ws)" using preserve_heap_all[OF ev d] by blast
  then show ?thesis by (simp add: r_type_def d)
qed
lemma eval_stmt_preserves_r_type:
  "eval_stmt t r h a OK s j \<Longrightarrow> r_type h i = Some q \<Longrightarrow> i < length h \<Longrightarrow> r_type j i = Some q"
  by (metis old_runtime)
lemma eval_stmt_preserves_r_muttype:
  "eval_stmt t r h a OK s j \<Longrightarrow> r_muttype h i = Some q \<Longrightarrow> i < length h \<Longrightarrow> r_muttype j i = Some q"
  unfolding r_muttype_def by (metis old_runtime)
lemma eval_stmt_preserves_r_muttype_backwards:
  "eval_stmt t r h a OK s j \<Longrightarrow> r_muttype j i = Some q \<Longrightarrow> i < length h \<Longrightarrow> r_muttype h i = Some q"
  unfolding r_muttype_def by (metis old_runtime)
lemma r_basetype_in_dom:
  "wf_heap t h \<Longrightarrow> r_basetype h i = Some c \<Longrightarrow> c < length t"
  by (auto simp: wf_heap_def wf_obj_def wf_rtypeuse_def r_basetype_def r_type_def
       dest: gget_dom; metis option.inject)
lemma sq_vpa_tt_eq_qq_abstract_state:
  "fst (vpa_mutability_tt_abstract_state a b) = vpa_mutability_qq_abstract_state (fst a) (fst b)"
  by (simp add: vpa_mutability_tt_abstract_state_def)
lemma sq_vpa_tt_eq_qq_readonly_state:
  "fst (vpa_mutability_tt_readonly_state a b) = vpa_mutability_qq_readonly_state (fst a) (fst b)"
  by (simp add: vpa_mutability_tt_readonly_state_def)
lemma collect_fields_consistent_through_runtime_static:
  "wf_class_table t \<Longrightarrow> base_subtype t c d \<Longrightarrow> collect_fields t c xs \<Longrightarrow> collect_fields t d ys \<Longrightarrow>
    gget xs i = Some a \<Longrightarrow> gget ys i = Some b \<Longrightarrow> a = b"
  by (meson field_lookup_def field_lookup_deterministic_rel field_inheritance_subtyping)
lemma sf_assignability_consistent_subtype:
  "wf_class_table t \<Longrightarrow> base_subtype t c d \<Longrightarrow> sf_assignability_rel t c i a \<Longrightarrow> sf_assignability_rel t d i b \<Longrightarrow> a = b"
  by (meson sf_assignability_deterministic_rel sf_assignability_subtyping)

lemma correspondence_to_typable:
  "this_loc r = Some l \<Longrightarrow> r_muttype h l = Some k \<Longrightarrow>
    (\<forall>n < length g. \<forall>b. gget g n = Some b \<longrightarrow>
       (case gget r n of None \<Rightarrow> False | Some v \<Rightarrow> typed_value t h k v b)) \<Longrightarrow>
    i < length g \<Longrightarrow> gget g i = Some a \<Longrightarrow> gget r i = Some (Iot j) \<Longrightarrow> wf_r_typable t h j a k"
  by (drule_tac x=i in spec, simp add: typed_value_def)
lemma Forall2_from_nth:
  "length xs = length ys \<Longrightarrow> (\<And>i a b. i < length xs \<Longrightarrow> gget xs i = Some a \<Longrightarrow> gget ys i = Some b \<Longrightarrow> P a b)
    \<Longrightarrow> list_all2 P xs ys"
  by (auto simp: list_all2_conv_all_nth gget_def)
lemma get_this_var_mapping_update_nonzero:
  "i \<noteq> 0 \<Longrightarrow> this_loc (r[i := v]) = this_loc r"
  by (cases r rule: this_loc.cases; cases i; simp)
lemmas get_this_var_mapping_update_vars_nonzero = get_this_var_mapping_update_nonzero

lemma receiver_fixed:
  "stmt_typing t g m a z \<Longrightarrow> eval_stmt t r h a OK s j \<Longrightarrow> this_loc r = this_loc s"
  by (induction arbitrary: r h s j rule: stmt_typing.induct; rotate_tac -1;
      (erule inv0 | erule inv1 | erule inv2 | erule inv3 | erule inv4 | erule inv5 | erule inv6);
      metis get_this_var_mapping_app_null_last get_this_var_mapping_update_nonzero outcome.distinct)
lemma eval_stmt_preserves_receiver_addr_typed:
  "stmt_typing t g m a z \<Longrightarrow> eval_stmt t r h a OK s j \<Longrightarrow> this_loc r = Some i \<Longrightarrow> this_loc s = Some i"
  by (metis receiver_fixed)
lemma eval_stmt_preserves_receiver_addr_typed_backwards:
  "config t g r h \<Longrightarrow> stmt_typing t g m a z \<Longrightarrow> eval_stmt t r h a OK s j \<Longrightarrow> this_loc s = Some i \<Longrightarrow> this_loc r = Some i"
  by (metis receiver_fixed)
lemma eval_stmt_preserves_receiver_addr_mapping_eq:
  "config t g r h \<Longrightarrow> stmt_typing t g m a z \<Longrightarrow> eval_stmt t r h a OK s j \<Longrightarrow> this_loc r = this_loc s"
  by (meson receiver_fixed)
lemma eval_stmt_preserves_receiver_addr_eq_loc':
  "config t g r h \<Longrightarrow> stmt_typing t g m a z \<Longrightarrow> eval_stmt t r h a OK s j \<Longrightarrow>
    this_loc r = Some i \<Longrightarrow> this_loc s = Some l \<Longrightarrow> i = l"
  by (metis receiver_fixed option.inject)

lemma preservation_skip:
  "stmt_typing t g m SSkip z \<Longrightarrow> config t g r h \<Longrightarrow> config t z r h"
  by (erule stmt_typing.cases; simp)
lemma extend_config:
  "config t g r h \<Longrightarrow> wf_stypeuse t (fst a) (snd a) \<Longrightarrow> config t (g @ [a]) (r @ [Null_a]) h"
  by (auto simp: config_def wf_senv_def wf_renv_def list_all_append valid_value_def
    get_this_var_mapping_app_null_last intro!: list_all2_appendI; simp add: typed_value_def)
lemma preservation_local_ok:
  "config t g r h \<Longrightarrow> stmt_typing t g m (SLocal a x) z \<Longrightarrow> eval_stmt t r h (SLocal a x) OK s j \<Longrightarrow> config t z s j"
  by (erule stmt_typing.cases; erule inv1; auto intro: extend_config)
lemma get_this_exists_from_wf_r_config:
  "config t g r h \<Longrightarrow> \<exists>i. this_loc r = Some i"
  unfolding config_def wf_renv_def by blast
lemma receiver_mutability_exists_from_bound:
  "i < length h \<Longrightarrow> \<exists>q. r_muttype h i = Some q"
  by (simp add: r_muttype_def r_type_def gget_def)
lemma receiver_mutability_exists_wf_renv:
  "wf_renv t r h \<Longrightarrow> this_loc r = Some i \<Longrightarrow> \<exists>q. r_muttype h i = Some q"
  unfolding wf_renv_def by (metis option.inject receiver_mutability_exists_from_bound)
lemma r_muttype_update_field_preserve:
  "r_muttype (update_field h n f v) i = r_muttype h i"
  by (cases "i = n"; auto simp: r_muttype_def r_type_def update_field_def gget_def nth_list_update split: if_splits; rule exI[where x="snd (rt_type (h ! i))"]; simp)
lemma r_muttype_app_preserve_old:
  "i < length h \<Longrightarrow> r_muttype (h @ [d]) i = r_muttype h i"
  by (simp add: r_muttype_def r_type_def heap_extension_preserves_objects)
lemma r_muttype_app_preserve_old_Some:
  "i < length h \<Longrightarrow> r_muttype (h @ [d]) i = Some q \<Longrightarrow> r_muttype h i = Some q"
  by (simp add: r_muttype_app_preserve_old)

lemma lookup_correspondence:
  "lookup_list g xs = Some ts \<Longrightarrow> list_all2 (\<lambda>i a. gget g i = Some a) xs ts"
  by (induction xs arbitrary: ts) (auto split: option.splits)
lemma static_getType_list_index_strong:
  "lookup_list (g::s_env) xs = Some ts \<Longrightarrow> gget xs i = Some j \<Longrightarrow> gget ts i = Some a \<Longrightarrow> gget g j = Some a"
  by (drule lookup_correspondence, drule (2) Forall2_nth_error, assumption)
lemma lookup_index:
  "lookup_list g xs = Some ts \<Longrightarrow> gget ts i = Some a \<Longrightarrow> \<exists>j. gget xs i = Some j \<and> gget g j = Some a"
  by (drule lookup_correspondence, auto simp: list_all2_conv_all_nth gget_def split: if_splits)
lemmas static_getType_list_nth_zs = lookup_index[where 'a=qualified_type]
lemmas runtime_lookup_list_nth_zs = lookup_index[where 'a=pvalue]

lemma config_context:
  "config t g r h \<Longrightarrow> \<exists>i k. this_loc r = Some i \<and> r_muttype h i = Some k \<and> list_all2 (typed_value t h k) r g"
  by (frule get_this_exists_from_wf_r_config, unfold config_def, blast dest: receiver_mutability_exists_wf_renv)
lemma runtime_value_base_subtype:
  assumes w: "config t g r h" and a: "gget g y = Some b" and v: "gget r y = Some (Iot i)"
    and c: "r_basetype h i = Some p"
  shows "base_subtype t p (snd b)"
proof -
  obtain k where "list_all2 (typed_value t h k) r g" using config_context[OF w] by blast
  then have "typed_value t h k (Iot i) b" using v a by (rule Forall2_nth_error)
  then show ?thesis using c by (auto simp: typed_value_def wf_r_typable_def r_basetype_def)
qed

abbreviation agrees where "agrees k b \<equiv> b = RDM_c \<or> bound_q_of b = runtime_q_of k"
lemma override_parameter_qualifier_typable:
  "agrees k b \<Longrightarrow> context_ok r p k \<Longrightarrow> qsub (view b p) c \<Longrightarrow> context_ok r c k"
  by (cases k; cases b; cases r; auto simp: context_ok_def qsub_def vpa_defs split: if_splits)
lemma override_return_qualifier_typable:
  "agrees k b \<Longrightarrow> context_ok r c k \<Longrightarrow> qsub c (view b p) \<Longrightarrow> context_ok r p k"
  by (cases k; cases b; cases r; auto simp: context_ok_def qsub_def vpa_defs split: if_splits)

lemma wf_r_typable_override_parameter:
  "agrees k b \<Longrightarrow> wf_r_typable t h i p k \<Longrightarrow> qualified_type_subtype t (adapt b p) c \<Longrightarrow> wf_r_typable t h i c k"
  by (frule qualified_type_subtype_base_subtype, drule qualified_type_subtype_q_subtype,
      simp only: adapt_def fst_conv snd_conv wf_r_typable_def,
      meson base_trans override_parameter_qualifier_typable)
lemma wf_r_typable_override_return:
  "agrees k b \<Longrightarrow> wf_r_typable t h i c k \<Longrightarrow> qualified_type_subtype t c (adapt b p) \<Longrightarrow> wf_r_typable t h i p k"
  by (frule qualified_type_subtype_base_subtype, drule qualified_type_subtype_q_subtype,
      simp only: adapt_def fst_conv snd_conv wf_r_typable_def,
      meson base_trans override_return_qualifier_typable)

lemma target_context:
  "r_muttype h i = Some k \<Longrightarrow> wf_r_typable t h i a p \<Longrightarrow> context_ok k (fst a) p"
  by (auto simp: r_muttype_def wf_r_typable_def)
lemma call_return_qualifier_typable_abstract:
  "context_ok k a p \<Longrightarrow> context_ok r b k \<Longrightarrow> qsub (vpa_mutability_qq_abstract_state a b) c \<Longrightarrow> context_ok r c p"
  by (cases k; cases r; cases p; auto simp: context_ok_def qsub_def vpa_defs split: if_splits)
lemma wf_r_typable_call_return_abstract:
  "r_muttype h i = Some k \<Longrightarrow> wf_r_typable t h i a p \<Longrightarrow> wf_r_typable t h j b k \<Longrightarrow>
   qualified_type_subtype t (vpa_mutability_tt_abstract_state a b) c \<Longrightarrow> wf_r_typable t h j c p"
  by (drule (1) target_context, frule qualified_type_subtype_base_subtype, drule qualified_type_subtype_q_subtype,
      simp only: vpa_mutability_tt_abstract_state_def fst_conv snd_conv wf_r_typable_def,
      meson base_trans call_return_qualifier_typable_abstract)
lemma call_return_qualifier_typable_readonly:
  "context_ok k a p \<Longrightarrow> context_ok r b k \<Longrightarrow> qsub (vpa_mutability_qq_readonly_state a b) c \<Longrightarrow> context_ok r c p"
  by (cases k; cases r; cases p; auto simp: context_ok_def qsub_def vpa_defs split: if_splits)
lemma wf_r_typable_call_return_readonly:
  "r_muttype h i = Some k \<Longrightarrow> wf_r_typable t h i a p \<Longrightarrow> wf_r_typable t h j b k \<Longrightarrow>
   qualified_type_subtype t (vpa_mutability_tt_readonly_state a b) c \<Longrightarrow> wf_r_typable t h j c p"
  by (drule (1) target_context, frule qualified_type_subtype_base_subtype, drule qualified_type_subtype_q_subtype,
      simp only: vpa_mutability_tt_readonly_state_def fst_conv snd_conv wf_r_typable_def,
      meson base_trans call_return_qualifier_typable_readonly)
lemma runtime_call_signature_refines:
  "config t g r h \<Longrightarrow> gget g y = Some a \<Longrightarrow> gget r y = Some (Iot i) \<Longrightarrow> r_basetype h i = Some c \<Longrightarrow>
   find_method t c n d \<Longrightarrow> find_method t (snd a) n e \<Longrightarrow>
   refines t (msignature d) (msignature e)"
  by (frule (3) runtime_value_base_subtype, unfold config_def, meson method_signature_refines_subtype)
lemma runtime_call_scope_eq:
  "config t g r h \<Longrightarrow> gget g y = Some a \<Longrightarrow> gget r y = Some (Iot i) \<Longrightarrow> r_basetype h i = Some c \<Longrightarrow>
   find_method t c n d \<Longrightarrow> find_method t (snd a) n e \<Longrightarrow>
   mscope (msignature d) = mscope (msignature e)"
  by (meson runtime_call_signature_refines method_signature_refinement_scope_eq)

lemma valid_typed:
  "typed_value t h k v a \<Longrightarrow> valid_value h v"
  by (cases v; auto simp: typed_value_def wf_r_typable_def valid_value_def r_type_def)
lemma widen_value:
  "wf_heap t h \<Longrightarrow> typed_value t h k v a \<Longrightarrow> qualified_type_subtype t a b \<Longrightarrow> typed_value t h k v b"
  by (cases v; simp only: typed_value_def pvalue.case; meson wf_r_typable_subtype)
lemma config_update:
  assumes w: "config t g r h" and nz: "x \<noteq> 0" and a: "gget g x = Some b"
    and good: "\<And>i k. this_loc r = Some i \<Longrightarrow> r_muttype h i = Some k \<Longrightarrow> typed_value t h k v b"
  shows "config t g (r[x := v]) h"
proof -
  have loc: "this_loc (r[x := v]) = this_loc r" using nz by (rule get_this_var_mapping_update_nonzero)
  have dom: "x < length g" using a by (rule gget_dom)
  have val: "valid_value h v" using config_context[OF w] good valid_typed by blast
  have renv: "wf_renv t (r[x := v]) h"
    using w val dom unfolding config_def wf_renv_def by (auto simp: loc intro: Forall_update)
  have env: "list_all2 (typed_value t h k) (r[x := v]) g"
    if l: "this_loc r = Some i" and q: "r_muttype h i = Some k" for i k
  proof -
    have old: "list_all2 (typed_value t h k) r g" using w l q unfolding config_def by blast
    show ?thesis by (rule Forall2_update[OF old dom]) (use good[OF l q] a in auto)
  qed
  show ?thesis using renv w env unfolding config_def by (simp add: loc)
qed

lemma preservation_varass_ok:
  assumes w: "config t g r h" and ht: "stmt_typing t g m (SVarAss x e) z"
      and ev: "eval_stmt t r h (SVarAss x e) OK s j"
  shows "config t z s j"
proof -
  obtain a b where z: "z = g" and nz: "x \<noteq> 0" and tx: "gget g x = Some b"
    and te: "expr_has_type t g m e a" and sub: "qualified_type_subtype t a b"
    using ht by (cases rule: stmt_typing.cases) auto
  obtain v where s: "s = r[x := v]" and j: "j = h" and ee: "eval_expr t r h e v OK r h"
    using ev by (auto elim: inv2)
  have wh: "wf_heap t h" using w unfolding config_def by blast
  show ?thesis unfolding z s j
    by (rule config_update[OF w nz tx], rule widen_value[OF wh _ sub],
        erule (1) expr_eval_preservation[OF _ _ w te ee])
qed

lemma runtime_qualifier_agrees_with_super_bound:
  assumes w: "wf_class_table t" and sub: "base_subtype t c p" and q: "wf_rtypeuse t r c" and b: "class_bound t p = Some k"
  shows "agrees r k"
  using sub q b
proof (induction arbitrary: k rule: base_subtype.induct)
  case (base_refl c)
  then show ?case by (auto simp: wf_rtypeuse_def)
next
  case (base_trans c d e)
  have dom: "d < length t" using base_subtype_domain base_trans.hyps(1) by blast
  obtain u where u: "find_class t d = Some u" using find_class_Some dom by blast
  have bd: "class_bound t d = Some (class_qualifier (csig u))" by (simp add: class_bound_def u)
  have "wf_rtypeuse t r d" unfolding wf_rtypeuse_def
    using dom bd base_trans.IH(1)[OF base_trans.prems(1) bd] by blast
  then show ?case using base_trans.IH(2) base_trans.prems by blast
next
  case (base_extends c d)
  obtain u where u: "find_class t c = Some u" "parent_class (csig u) = Some d"
    using base_extends.hyps(3) by (auto simp: parent_lookup_def bind_eq_Some_conv)
  have bd: "class_bound t c = Some (class_qualifier (csig u))" by (simp add: class_bound_def u)
  have "class_qualifier (csig u) = k \<or> k = RDM_c" using class_at[OF w u(1)]
    by (auto simp: wf_class_def Let_def u(2) base_extends.prems(2))
  then show ?case using base_extends.prems(1) by (auto simp: wf_rtypeuse_def bd)
qed

lemma heap_agrees:
  assumes w: "wf_class_table t" and h: "wf_heap t j" and c: "r_basetype j i = Some e" and k: "r_muttype j i = Some q"
  shows "\<forall>d b. base_subtype t e d \<longrightarrow> class_bound t d = Some b \<longrightarrow> agrees q b"
proof -
  obtain u where u: "gget j i = Some u" "snd (rt_type u) = e" "fst (rt_type u) = q"
    using c k by (auto simp: r_basetype_def r_muttype_def r_type_def)
  have "wf_obj t j i" using h gget_dom[OF u(1)] unfolding wf_heap_def by blast
  then have "wf_rtypeuse t q e" by (simp add: wf_obj_def u)
  then show ?thesis using runtime_qualifier_agrees_with_super_bound[OF w] by blast
qed

lemma refinement_preserves_return_typability:
  "refines t a b \<Longrightarrow> (\<forall>d q. base_subtype t c d \<longrightarrow> class_bound t d = Some q \<longrightarrow> agrees k q) \<Longrightarrow>
   base_subtype t c (snd (mreceiver a)) \<Longrightarrow> wf_r_typable t h i (mret a) k \<Longrightarrow> wf_r_typable t h i (mret b) k"
proof (induction rule: refines.induct)
  case (chain a m b)
  have "base_subtype t c (snd (mreceiver m))"
    using chain.hyps(1) chain.prems(2) by (meson base_subtype_domain base_trans method_signature_refinement_receiver_base)
  then show ?case using chain.IH chain.prems by blast
qed (assumption, unfold compatible_def, blast intro: wf_r_typable_override_return)

lemma override_preserves_callee_frame:
  assumes w: "config t (initial_env p) (Iot i # vs) h" and c: "r_basetype h i = Some e"
    and sub: "base_subtype t e (snd (mreceiver a))" and bd: "class_bound t (snd (mreceiver a)) = Some b"
    and "base_subtype t (snd (mreceiver a)) (snd (mreceiver p))" and wf: "wf_senv t (initial_env a)"
    and cmp: "compatible t b a p"
  shows "config t (initial_env a) (Iot i # vs) h"
proof -
  obtain k where k: "r_muttype h i = Some k" and pair: "list_all2 (typed_value t h k) (Iot i # vs) (initial_env p)"
    using config_context[OF w] by auto
  have ag: "agrees k b" using heap_agrees[OF _ _ c k] w sub bd unfolding config_def by blast
  have old: "context_ok k (recv p) k" using pair k
    by (auto simp: typed_value_def wf_r_typable_def r_muttype_def)
  have new: "context_ok k (recv a) k" using cmp override_parameter_qualifier_typable[OF ag old]
    by (simp add: compatible_def adapt_def)
  have rec_ok: "typed_value t h k (Iot i) (mreceiver a)" using sub new c k
    by (auto simp: r_basetype_def r_muttype_def typed_value_def wf_r_typable_def)
  have pars: "list_all2 (typed_value t h k) vs (mparams a)"
  proof -
    have prev: "list_all2 (typed_value t h k) vs (mparams p)" using pair by simp
    have rel: "list_all2 (\<lambda>x y. qualified_type_subtype t (adapt b x) y) (mparams p) (mparams a)"
      using cmp unfolding compatible_def by blast
    show ?thesis by (rule list_all2_trans[OF _ prev rel], rename_tac v x y, case_tac v,
      auto simp: typed_value_def intro: wf_r_typable_override_parameter[OF ag])
  qed
  show ?thesis using w wf rec_ok pars list_all2_lengthD[OF pars] by (auto simp: config_def k)
qed

lemma refinement_preserves_callee_frame:
  "refines t a p \<Longrightarrow> config t (initial_env p) (Iot i # vs) h \<Longrightarrow> r_basetype h i = Some e \<Longrightarrow>
    base_subtype t e (snd (mreceiver a)) \<Longrightarrow> config t (initial_env a) (Iot i # vs) h"
proof (induction rule: refines.induct)
  case (chain a m p)
  have "base_subtype t e (snd (mreceiver m))"
    using chain.hyps(1) chain.prems(3) by (meson base_subtype_domain base_trans method_signature_refinement_receiver_base)
  then show ?case using chain.IH chain.prems by blast
qed (meson override_preserves_callee_frame)+
lemma refinement_preserves_call_result_abstract:
  "wf_class_table t \<Longrightarrow> wf_heap t h \<Longrightarrow> r_basetype h i = Some e \<Longrightarrow> r_muttype h i = Some k \<Longrightarrow>
   wf_r_typable t h i x p \<Longrightarrow> refines t a b \<Longrightarrow> base_subtype t e (snd (mreceiver a)) \<Longrightarrow>
   wf_r_typable t h j (mret a) k \<Longrightarrow> qualified_type_subtype t (vpa_mutability_tt_abstract_state x (mret b)) z \<Longrightarrow>
   wf_r_typable t h j z p"
  by (frule (3) heap_agrees, meson wf_r_typable_call_return_abstract refinement_preserves_return_typability)
lemma refinement_preserves_call_result_readonly:
  "wf_class_table t \<Longrightarrow> wf_heap t h \<Longrightarrow> r_basetype h i = Some e \<Longrightarrow> r_muttype h i = Some k \<Longrightarrow>
   wf_r_typable t h i x p \<Longrightarrow> refines t a b \<Longrightarrow> base_subtype t e (snd (mreceiver a)) \<Longrightarrow>
   wf_r_typable t h j (mret a) k \<Longrightarrow> qualified_type_subtype t (vpa_mutability_tt_readonly_state x (mret b)) z \<Longrightarrow>
   wf_r_typable t h j z p"
  by (frule (3) heap_agrees, meson wf_r_typable_call_return_readonly refinement_preserves_return_typability)

end
