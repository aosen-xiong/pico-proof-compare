theory LabelHeap imports Labels begin

lemma put_origin:
  "gget h i = Some u \<Longrightarrow> gget (update_field h i f v) l = Some d \<Longrightarrow>
    gget h l = Some d \<or> (l=i \<and> d = Obj (rt_type u) ((fields_map u)[f := v]))"
  by (cases "i=l"; auto simp: update_field_def update_diff update_same dest: gget_dom)
lemma slot_origin:
  "gget (xs[f := v]) n = Some w \<Longrightarrow> gget xs n = Some w \<or> (n = f \<and> w = v)"
  by (metis update_diff update_same gget_dom length_list_update option.inject)
lemma put_graph:
  assumes graph: "graph_ok P L t h" and obj: "gget h i = Some u"
    and lookup: "field_lookup t (snd (rt_type u)) f d"
    and edge: "\<And>j. v = Iot j \<Longrightarrow> link P (L i) (L j) (mutability (ftype d))"
  shows "graph_ok P L t (update_field h i f v)"
proof (unfold graph_ok_def, intro conjI allI impI)
  fix l c vs assume got: "gget (update_field h i f v) l = Some (Obj (Imm_r,c) vs)"
  show "L l = lo P" using put_origin[OF obj got] graph obj
    by (cases u; auto simp: graph_ok_def)
next
  fix l a n e j
  assume got: "gget (update_field h i f v) l = Some a" and fd: "field_lookup t (snd (rt_type a)) n e"
    and val: "gget (fields_map a) n = Some (Iot j)"
  show "link P (L l) (L j) (mutability (ftype e))"
  proof (cases "gget h l = Some a")
    case True then show ?thesis by (rule graph_link[OF graph _ fd val])
  next
    case False
    then have eq: "l=i" "a = Obj (rt_type u) ((fields_map u)[f := v])" using put_origin[OF obj got] by auto
    have sub: "field_lookup t (snd (rt_type u)) n e" using fd by (simp add: eq)
    have get: "gget ((fields_map u)[f := v]) n = Some (Iot j)" using val by (simp add: eq)
    show ?thesis using slot_origin[OF get] graph_link[OF graph obj sub] edge eq(1)
      field_lookup_deterministic_rel[OF lookup] sub by metis
  qed
qed

lemma guarded_mut:
  "slot_view m a k = Assignable \<Longrightarrow> sf_assignability_rel t c f k \<Longrightarrow>
    protected_field t c f \<or> strict_scope m \<Longrightarrow> a = MutQ"
  unfolding protected_field_def slot_view_def vpa_defs
  by (auto split: if_splits; metis sf_assignability_deterministic_rel assignability.distinct)
lemma write_labels:
  assumes p: "valid_pal P" and w: "config t g r h" and graph: "graph_ok P L t h" and env: "vars_ok P L g r"
    and safe: "readonly_scope m" and ht: "stmt_typing t g m (SFldWrite x f y) z"
    and rx: "gget r x = Some (Iot i)" and obj: "gget h i = Some u" and ry: "gget r y = Some v"
  shows "graph_ok P L t (update_field h i f v) \<and> guards P L t m h (update_field h i f v) \<and> z=g"
proof -
  obtain a b d k where ax: "gget g x = Some a" and by': "gget g y = Some b"
    and fd: "field_lookup t (snd a) f d" and rel: "sf_assignability_rel t (snd a) f k"
    and sub: "qualified_type_subtype t b (field_view m (fst a) d)" and ok: "slot_view m (fst a) k = Assignable"
    and z: "z=g" using ht by (cases rule: stmt_typing.cases) auto
  note base = at_base[OF w ax rx obj]
  note tx = env_tag[OF env ax rx]
  have graph': "graph_ok P L t (update_field h i f v)"
  proof (rule put_graph[OF graph obj field_inheritance_subtyping[OF base fd]])
    fix j assume eq: "v = Iot j"
    have arg: "tag P (fst b) (L j)" by (rule env_tag[OF env by' ry[unfolded eq]])
    show "link P (L i) (L j) (mutability (ftype d))"
      using tag_sub[OF arg qualified_type_subtype_q_subtype[OF sub]]
      by (simp add: field_view_def safe; blast intro: tag_write[OF p tx])
  qed
  have guard: "guards P L t m h (update_field h i f v)"
  proof (unfold guards_def, intro allI impI)
    fix l q c vs n
    assume out: "L l \<noteq> hi P" and start: "gget h l = Some (Obj (q,c) vs)"
      and cond: "protected_field t c n \<or> strict_scope m"
    show "unchanged (update_field h i f v) l (q,c) vs n"
    proof (rule same_other[OF start], intro impI notI)
      assume l: "l=i" and n: "n=f"
      have "u = Obj (q,c) vs" using start obj l by simp
      then have rf: "sf_assignability_rel t c n k" using sf_assignability_subtyping[OF base rel] n by simp
      show False using tx out by (simp add: guarded_mut[OF ok rf cond] l)
    qed
  qed
  show ?thesis using graph' guard z by blast
qed

lemma repaint:
  assumes graph: "graph_ok P L t h" and wf: "wf_heap t h" and keep: "keeps L h M"
  shows "graph_ok P M t h"
proof (unfold graph_ok_def, intro conjI allI impI)
  show "\<And>i c vs. gget h i = Some (Obj (Imm_r,c) vs) \<Longrightarrow> M i = lo P"
    using graph keep unfolding graph_ok_def keeps_def by (metis gget_dom)
next
  fix i u f d j
  assume obj: "gget h i = Some u" and field: "field_lookup t (snd (rt_type u)) f d"
    and slot: "gget (fields_map u) f = Some (Iot j)"
  have raw: "raw_edge h i j" using obj slot unfolding raw_edge_def by blast
  show "link P (M i) (M j) (mutability (ftype d))"
    using graph_link[OF graph obj field slot] keep gget_dom[OF obj] wf_raw_edge_target_dom[OF wf raw]
    unfolding keeps_def by simp
qed
lemma appended:
  "gget (h @ [u]) i = Some a \<Longrightarrow> gget h i = Some a \<or> (i = length h \<and> a = u)"
  by (auto simp: gget_def nth_append split: if_splits)
lemma append_graph:
  assumes old: "graph_ok P M t h" and imm: "q = Imm_r \<Longrightarrow> M (length h) = lo P"
    and fields: "collect_fields t c fs"
    and links: "list_all2 (\<lambda>v f. \<forall>j. v = Iot j \<longrightarrow> link P (M (length h)) (M j) (mutability (ftype f))) vs fs"
  shows "graph_ok P M t (h @ [Obj (q,c) vs])"
proof (unfold graph_ok_def, intro conjI allI impI)
  fix i a ws assume get: "gget (h @ [Obj (q,c) vs]) i = Some (Obj (Imm_r,a) ws)"
  show "M i = lo P" using appended[OF get] imm old unfolding graph_ok_def by auto
next
  fix i u f d j
  assume get: "gget (h @ [Obj (q,c) vs]) i = Some u" and fd: "field_lookup t (snd (rt_type u)) f d"
    and val: "gget (fields_map u) f = Some (Iot j)"
  show "link P (M i) (M j) (mutability (ftype d))"
  proof (cases "gget h i = Some u")
    case True then show ?thesis by (rule graph_link[OF old _ fd val])
  next
    case False
    then have eq: "i = length h" "u = Obj (q,c) vs" using appended[OF get] by auto
    have "field_lookup t c f d" using fd by (simp add: eq)
    then have slot: "gget fs f = Some d" using fields unfolding field_lookup_def by (metis collect_fields_deterministic_rel)
    have v: "gget vs f = Some (Iot j)" using val by (simp add: eq)
    show ?thesis using Forall2_nth_error[OF links v slot] by (simp add: eq)
  qed
qed

lemma create_labels:
  assumes p: "valid_pal P" and w: "config t g r h" and graph: "graph_ok P L t h" and env: "vars_ok P L g r"
    and ctx: "ctx_ok P r h" and ht: "stmt_typing t g m (SNew x b c ys) z"
    and rc: "gget r 0 = Some (Iot i)" and vs: "lookup_list r ys = Some xs" and q: "r_muttype h i = Some k"
  shows "\<exists>M. keeps L h M \<and> graph_ok P M t (h @ [Obj (vpa_mutability_object_creation k b,c) xs]) \<and>
    vars_ok P M z (r[x := Iot (length h)])"
proof -
  let ?M = "L(length h := color P b)"
  have keep: "keeps L h ?M" by (auto simp: keeps_def)
  have vars: "vars_ok P ?M g r" by (rule lift_env[OF w env keep])
  obtain a ts u where tx: "gget g x = Some a" and zs: "lookup_list g ys = Some ts"
    and ctor: "constructor_sig_lookup t c = Some u"
    and bd: "vpa_mutability_bound (bound_q_of b) (cqualifier u) = bound_q_of b"
    and ts: "list_all2 (qualified_type_subtype t) ts (map (adapt b) (cparams u))"
    and sub: "qualified_type_subtype t (bound_q_of b,c) a" and z: "z=g"
    using ht by (cases rule: stmt_typing.cases) auto
  have wt: "wf_class_table t" and wh: "wf_heap t h" using w unfolding config_def by auto
  obtain fs where fs: "collect_fields t c fs"
    "list_all2 (\<lambda>a f. qualified_type_subtype t (adapt (cqualifier u) a) (init_type (cqualifier u) f)) (cparams u) fs"
    using constructor_lookup_wf[OF wt constructor_sig_lookup_dom[OF ctor] ctor] unfolding wf_constructor_def by blast
  have self: "this_loc r = Some i" using rc by (cases r rule: this_loc.cases; simp add: gget_def)
  have imm: "k = Imm_r \<Longrightarrow> orig P = lo P" using ctx self q unfolding ctx_ok_def by blast
  have val: "marked P ?M (Iot (length h)) (bound_q_of b,c)" by (cases b; simp add: marked_def)
  show ?thesis unfolding z
    apply (intro exI conjI, rule keep)
    apply (rule append_graph[OF repaint[OF graph wh keep] _ fs(1)])
    apply (cases b; auto intro: imm)
    using init_links[OF p bd marked_args[OF w vars vs zs] ts fs(2)] apply simp
    by (rule mark_update[OF vars tx mark_sub[OF val sub]])
qed

end
