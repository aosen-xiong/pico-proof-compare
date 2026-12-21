theory HeapChange imports Properties begin

definition grows where
  "grows h j \<longleftrightarrow> (\<forall>i a. r_type h i = Some a \<longrightarrow> r_type j i = Some a)"
lemma grow_dom:
  "grows h j \<Longrightarrow> i < length h \<Longrightarrow> i < length j"
  unfolding grows_def r_type_def by (auto simp: gget_def split: if_splits; force)
lemma grow_value:
  "grows h j \<Longrightarrow> typed_value t h k v a \<Longrightarrow> typed_value t j k v a"
  by (cases v; simp only: typed_value_def pvalue.case wf_r_typable_def grows_def; blast)
lemma grow_slot:
  "grows h j \<Longrightarrow> slot_ok t h q v f \<Longrightarrow> slot_ok t j q v f"
  by (cases v; simp only: slot_ok_def pvalue.case grows_def; blast)
lemma move_object:
  "grows h j \<Longrightarrow> wf_obj t h i \<Longrightarrow> gget h i = Some d \<Longrightarrow> gget j i = Some d \<Longrightarrow> wf_obj t j i"
  unfolding wf_obj_def by (auto intro: list_all2_mono grow_slot; blast intro: list_all2_mono grow_slot)
lemma grow_valid:
  "grows h j \<Longrightarrow> valid_value h v \<Longrightarrow> valid_value j v"
  by (cases v; auto simp: valid_value_def gget_def dest: grow_dom split: if_splits)
lemma grow_config:
  assumes w: "config t g r h" and a: "grows h j" and b: "wf_heap t j"
  shows "config t g r j"
proof -
  obtain i k where l: "this_loc r = Some i" and q: "r_muttype h i = Some k"
    and env: "list_all2 (typed_value t h k) r g" using config_context[OF w] by blast
  have qj: "r_muttype j i = Some k" using a q unfolding grows_def r_muttype_def by auto
  have rj: "wf_renv t r j" using w grow_dom[OF a] grow_valid[OF a]
    unfolding config_def wf_renv_def list_all_iff by blast
  have ej: "list_all2 (typed_value t j k) r g" using env by (rule list_all2_mono) (rule grow_value[OF a])
  show ?thesis using w b rj ej by (auto simp: config_def l qj)
qed

lemma put_grows: "grows h (update_field h n f v)"
  by (auto simp: grows_def update_field_def r_type_def gget_def nth_list_update split: if_splits)
lemma put_heap:
  assumes w: "wf_heap t h" and d: "gget h n = Some u"
    and f: "field_lookup t (snd (rt_type u)) i b" and v: "slot_ok t h (fst (rt_type u)) x b"
  shows "wf_heap t (update_field h n i x)"
proof -
  let ?j = "update_field h n i x"
  have dom: "n < length h" using d by (rule gget_dom)
  have old: "wf_obj t h n" using w dom unfolding wf_heap_def by blast
  obtain fs where fs: "collect_fields t (snd (rt_type u)) fs" "gget fs i = Some b"
    using f unfolding field_lookup_def by blast
  have wt: "wf_rtypeuse t (fst (rt_type u)) (snd (rt_type u))"
    using old unfolding wf_obj_def by (simp add: d)
  have slots: "list_all2 (slot_ok t h (fst (rt_type u))) (fields_map u) fs"
    using old fs(1) unfolding wf_obj_def by (simp add: d; metis collect_fields_deterministic_rel)
  have put: "list_all2 (slot_ok t h (fst (rt_type u))) ((fields_map u)[i := x]) fs"
    by (rule Forall2_update[OF slots gget_dom[OF fs(2)]]) (use v fs(2) in auto)
  have moved: "list_all2 (slot_ok t ?j (fst (rt_type u))) ((fields_map u)[i := x]) fs"
    using put by (rule list_all2_mono) (rule grow_slot[OF put_grows])
  show ?thesis unfolding wf_heap_def
  proof (intro allI impI)
    fix m assume m: "m < length ?j"
    have mh: "m < length h" using m by (simp add: update_field_length)
    show "wf_obj t ?j m"
    proof (cases "m = n")
      case True
      have e: "gget ?j n = Some (Obj (rt_type u) ((fields_map u)[i := x]))"
        by (simp add: update_field_def d update_same dom)
      show ?thesis unfolding True wf_obj_def
        using wt fs(1) moved list_all2_lengthD[OF moved] by (simp add: e; blast)
    next
      case False
      obtain y where y: "gget h m = Some y" using gget_Some[OF mh] by blast
      have "gget ?j m = Some y" by (simp add: update_field_def d update_diff[OF not_sym[OF False]] y)
      then show ?thesis using w mh y unfolding wf_heap_def by (meson move_object put_grows)
    qed
  qed
qed

lemma write_qualifier:
  "context_ok q a k \<Longrightarrow> context_ok z b k \<Longrightarrow> qsub b (fst (field_view s a f)) \<Longrightarrow>
   heap_ok z (vpa_mutability_rec_fld q (mutability (ftype f)))"
  by (cases "mutability (ftype f)"; cases q; cases k; cases z;
      auto simp: context_ok_def heap_ok_def qsub_def field_view_def vpa_defs split: if_splits)

lemma write_slot:
  "context_ok q a k \<Longrightarrow> typed_value t h k v b \<Longrightarrow> qualified_type_subtype t b (field_view s a f) \<Longrightarrow>
    slot_ok t h q v f"
  apply (frule qualified_type_subtype_base_subtype, drule qualified_type_subtype_q_subtype)
  apply (cases v; simp only: typed_value_def slot_ok_def pvalue.case wf_r_typable_def)
  by (metis base_trans write_qualifier field_view_def snd_conv)

lemma write_config:
  assumes w: "config t g r h" and x: "gget g m = Some a" and y: "gget g n = Some b"
    and f: "field_lookup t (snd a) i d" and sub: "qualified_type_subtype t b (field_view s (fst a) d)"
    and rx: "gget r m = Some (Iot l)" and ry: "gget r n = Some v" and u: "gget h l = Some obj"
  shows "config t g r (update_field h l i v)"
proof -
  obtain k where env: "list_all2 (typed_value t h k) r g" using config_context[OF w] by blast
  have wh: "wf_heap t h" using w unfolding config_def by blast
  have base: "base_subtype t (snd (rt_type obj)) (snd a)"
    and ctx: "context_ok (fst (rt_type obj)) (fst a) k"
    using Forall2_nth_error[OF env rx x] by (simp_all add: typed_value_def wf_r_typable_def r_type_def u)
  show ?thesis
    by (rule grow_config[OF w put_grows], rule put_heap[OF wh u field_inheritance_subtyping[OF base f]],
        rule write_slot[OF ctx Forall2_nth_error[OF env ry y] sub])
qed

lemma preservation_fldwrite_ok:
  "config t g r h \<Longrightarrow> stmt_typing t g m (SFldWrite x f y) z \<Longrightarrow>
   eval_stmt t r h (SFldWrite x f y) OK r j \<Longrightarrow> config t z r j"
  by (erule stmt_typing.cases; erule inv3; auto intro: write_config)
lemmas preservation_fldwrite_ok_abstract_state = preservation_fldwrite_ok[where m=AbstractState]
lemmas preservation_fldwrite_ok_readonly_state = preservation_fldwrite_ok[where m=ReadonlyState]

lemma append_grows: "grows h (h @ [d])"
  unfolding grows_def r_type_def by (auto simp: gget_def nth_append split: if_splits)
lemma append_heap:
  assumes w: "wf_heap t h" and q: "wf_rtypeuse t r c" and fs: "collect_fields t c ds"
    and vs: "list_all2 (slot_ok t h r) xs ds"
  shows "wf_heap t (h @ [Obj (r,c) xs])"
proof -
  let ?j = "h @ [Obj (r,c) xs]"
  have new: "list_all2 (slot_ok t ?j r) xs ds"
    using vs by (rule list_all2_mono) (rule grow_slot[OF append_grows])
  show ?thesis unfolding wf_heap_def
  proof (intro allI impI)
    fix i assume i: "i < length ?j"
    show "wf_obj t ?j i"
    proof (cases "i = length h")
      case True
      then show ?thesis using new list_all2_lengthD[OF vs] fs q by (simp add: wf_obj_def gget_last; blast)
    next
      case False
      have old: "i < length h" using i False by simp
      obtain u where u: "gget h i = Some u" using gget_Some[OF old] by blast
      have "gget ?j i = Some u" using u heap_extension_preserves_objects[OF old] by simp
      then show ?thesis using u w old unfolding wf_heap_def by (meson move_object append_grows)
    qed
  qed
qed

lemma create_agrees:
  "vpa_mutability_bound (bound_q_of b) d = bound_q_of b \<Longrightarrow> agrees (vpa_mutability_object_creation k b) d"
  by (cases k; cases b; cases d; simp add: vpa_defs)
lemma create_ok: "context_ok (vpa_mutability_object_creation k b) (bound_q_of b) k"
  by (cases k; cases b; simp add: context_ok_def vpa_defs)
lemma init_qual:
  "vpa_mutability_bound (bound_q_of b) d = bound_q_of b \<Longrightarrow>
   context_ok r x k \<Longrightarrow> qsub x (view b p) \<Longrightarrow> qsub (view d p) (vpa_mutability_constructor_fld d f) \<Longrightarrow>
   heap_ok r (vpa_mutability_rec_fld (vpa_mutability_object_creation k b) f)"
  by (cases b; cases d; cases f; cases k; cases r;
      auto simp: vpa_defs context_ok_def qsub_def heap_ok_def split: if_splits)

abbreviation init_type where
  "init_type d f \<equiv> (vpa_mutability_constructor_fld d (mutability (ftype f)),f_base_type (ftype f))"
lemma init_slot:
  assumes bd: "vpa_mutability_bound (bound_q_of b) d = bound_q_of b"
    and v: "typed_value t h k x a" and s: "qualified_type_subtype t a (adapt b p)"
    and sub: "qualified_type_subtype t (adapt d p) (init_type d f)"
  shows "slot_ok t h (vpa_mutability_object_creation k b) x f"
proof -
  have bs: "base_subtype t (snd a) (f_base_type (ftype f))"
    using qualified_type_subtype_base_subtype[OF s] qualified_type_subtype_base_subtype[OF sub]
    by (simp add: adapt_def; meson base_trans)
  show ?thesis using v qualified_type_subtype_q_subtype[OF s] qualified_type_subtype_q_subtype[OF sub]
    by (cases x; simp only: typed_value_def slot_ok_def wf_r_typable_def pvalue.case adapt_def fst_conv;
        meson base_trans bs init_qual[OF bd])
qed

lemma init_list:
  assumes bd: "vpa_mutability_bound (bound_q_of b) d = bound_q_of b"
    and vs: "list_all2 (typed_value t h k) xs ts"
    and ts: "list_all2 (qualified_type_subtype t) ts (map (adapt b) ps)"
    and ps: "list_all2 (\<lambda>p f. qualified_type_subtype t (adapt d p) (init_type d f)) ps fs"
  shows "list_all2 (slot_ok t h (vpa_mutability_object_creation k b)) xs fs"
proof -
  have "list_all2 (\<lambda>x p. \<exists>a. typed_value t h k x a \<and> qualified_type_subtype t a (adapt b p)) xs ps"
    by (rule list_all2_trans[OF _ vs ts[unfolded list_all2_map2]]) blast
  then show ?thesis using ps by (rule list_all2_trans[rotated 1]) (blast intro: init_slot[OF bd])
qed

lemma new_config:
  assumes w: "config t g r h" and tx: "gget g x = Some a" and zs: "lookup_list g ys = Some ts"
    and ctor: "constructor_sig_lookup t c = Some u" and nz: "x \<noteq> 0"
    and bd: "vpa_mutability_bound (bound_q_of b) (cqualifier u) = bound_q_of b"
    and ts: "list_all2 (qualified_type_subtype t) ts (map (adapt b) (cparams u))"
    and sub: "qualified_type_subtype t (bound_q_of b,c) a" and rc: "gget r 0 = Some (Iot i)"
    and vs: "lookup_list r ys = Some xs" and q: "r_muttype h i = Some k"
  shows "config t g (r[x := Iot (length h)]) (h @ [Obj (vpa_mutability_object_creation k b,c) xs])"
proof -
  let ?v = "vpa_mutability_object_creation k b"
  let ?j = "h @ [Obj (?v,c) xs]"
  have wt: "wf_class_table t" and wh: "wf_heap t h" using w unfolding config_def by auto
  have dom: "c < length t" by (rule constructor_sig_lookup_dom[OF ctor])
  have cons: "wf_constructor t c u" using constructor_lookup_wf[OF wt dom ctor] .
  have wr: "wf_rtypeuse t ?v c" using cons dom create_agrees[OF bd, of k]
    unfolding wf_constructor_def wf_rtypeuse_def by blast
  have l: "this_loc r = Some i" using rc by (cases r rule: this_loc.cases; simp add: gget_def)
  have vsok: "list_all2 (typed_value t h k) xs ts" by (rule runtime_lookup_list_preserves_typing[OF l q w zs vs])
  obtain fs where fs: "collect_fields t c fs"
    "list_all2 (\<lambda>a f. qualified_type_subtype t (adapt (cqualifier u) a) (init_type (cqualifier u) f)) (cparams u) fs"
    using cons unfolding wf_constructor_def by blast
  have fresh: "wf_heap t ?j" by (rule append_heap[OF wh wr fs(1) init_list[OF bd vsok ts fs(2)]])
  have moved: "config t g r ?j" by (rule grow_config[OF w append_grows fresh])
  have mu: "r_muttype ?j i = Some k" using q by (auto simp: r_muttype_def r_type_def gget_def nth_append split: if_splits)
  have val: "typed_value t ?j k (Iot (length h)) (bound_q_of b,c)"
    by (simp add: typed_value_def wf_r_typable_def r_type_def gget_last create_ok base_refl[OF dom])
  show ?thesis by (rule config_update[OF moved nz tx]) (use widen_value[OF fresh val sub] in \<open>auto simp: l mu\<close>)
qed
lemma preservation_new_ok:
  "config t g r h \<Longrightarrow> stmt_typing t g m (SNew x b c ys) z \<Longrightarrow>
   eval_stmt t r h (SNew x b c ys) OK s j \<Longrightarrow> config t z s j"
  by (erule stmt_typing.cases; erule inv4; auto intro: new_config)

end
