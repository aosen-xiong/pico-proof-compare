theory Labels imports ReadonlyFrame begin

datatype palette = Pal (lo: nat) (hi: nat) (orig: nat) (arc: "nat \<Rightarrow> nat \<Rightarrow> bool")
type_synonym paint = "nat \<Rightarrow> nat"
definition valid_pal where
  "valid_pal P \<longleftrightarrow> (\<forall>x. arc P x x \<and> arc P (lo P) x \<and> (arc P (hi P) x \<longrightarrow> x = hi P)) \<and> arc P (orig P) (hi P)"
fun lower where
  "lower i 0 = (i::nat)"
| "lower i (Suc x) = x"
definition enter where
  "enter P i = Pal (Suc (lo P)) 0 (Suc i) (\<lambda>x y. arc P (lower i x) (lower i y) \<and> (x=0 \<longrightarrow> y=0))"
lemma enter_valid: "valid_pal P \<Longrightarrow> valid_pal (enter P i)"
  by (auto simp: valid_pal_def enter_def)
fun tag where
  "tag P MutQ x = (x = hi P)"
| "tag P ImmQ x = (x = lo P)"
| "tag P RDMQ x = (x = orig P)"
| "tag P ROQ x = True"
| "tag P LostQ x = True"
| "tag P BotQ x = False"
fun link where
  "link P x y Mut_f = arc P x y"
| "link P x y Imm_f = (y = lo P)"
| "link P x y RDM_f = (y = x)"
| "link P x y RO_f = True"
definition marked where
  "marked P (L::paint) v a \<longleftrightarrow> (\<forall>i. v = Iot i \<longrightarrow> tag P (fst a) (L i))"
definition vars_ok where
  "vars_ok P L g r \<longleftrightarrow> (\<forall>x i a. gget g x = Some a \<longrightarrow> gget r x = Some (Iot i) \<longrightarrow> tag P (fst a) (L i))"
definition graph_ok where
  "graph_ok P (L::paint) t h \<longleftrightarrow>
    (\<forall>i c vs. gget h i = Some (Obj (Imm_r,c) vs) \<longrightarrow> L i = lo P) \<and>
    (\<forall>i u f d j. gget h i = Some u \<longrightarrow> field_lookup t (snd (rt_type u)) f d \<longrightarrow>
      gget (fields_map u) f = Some (Iot j) \<longrightarrow> link P (L i) (L j) (mutability (ftype d)))"
definition ctx_ok where
  "ctx_ok P r h \<longleftrightarrow> (\<forall>i. this_loc r = Some i \<longrightarrow> r_muttype h i = Some Imm_r \<longrightarrow> orig P = lo P)"
definition keeps where "keeps (L::paint) (h::pheap) M \<longleftrightarrow> (\<forall>i < length h. M i = L i)"
definition guards where
  "guards P L t m h j \<longleftrightarrow> (\<forall>i q c vs n. L i \<noteq> hi P \<longrightarrow> gget h i = Some (Obj (q,c) vs) \<longrightarrow>
   protected_field t c n \<or> strict_scope m \<longrightarrow> unchanged j i (q,c) vs n)"

lemma lift_graph:
  "graph_ok P L t h \<Longrightarrow> graph_ok (enter P i) (Suc \<circ> L) t h"
proof -
  have up: "\<And>x y d. link P x y d \<Longrightarrow> link (enter P i) (Suc x) (Suc y) d"
    by (case_tac d; simp add: enter_def)
  show "graph_ok P L t h \<Longrightarrow> graph_ok (enter P i) (Suc \<circ> L) t h"
    unfolding graph_ok_def by (auto simp: comp_def intro: up; simp add: enter_def)
qed
lemma lower_graph:
  "graph_ok (enter P i) M t h \<Longrightarrow> graph_ok P (lower i \<circ> M) t h"
proof -
  have down: "\<And>x y d. link (enter P i) x y d \<Longrightarrow> link P (lower i x) (lower i y) d"
    by (case_tac d; auto simp: enter_def)
  show "graph_ok (enter P i) M t h \<Longrightarrow> graph_ok P (lower i \<circ> M) t h"
    unfolding graph_ok_def by (auto simp: comp_def intro: down; simp add: enter_def)
qed
lemma tag_sub: "tag P a x \<Longrightarrow> qsub a b \<Longrightarrow> tag P b x \<and> b \<noteq> LostQ"
  by (auto simp: qsub_def)
lemma tag_read:
  "valid_pal P \<Longrightarrow> tag P a x \<Longrightarrow> link P x y d \<Longrightarrow> tag P (vpa_mutability_stype_fld_readonly_state a d) y"
  by (cases a; cases d; auto simp: valid_pal_def vpa_defs)
lemma tag_write:
  "valid_pal P \<Longrightarrow> tag P a x \<Longrightarrow> tag P (vpa_mutability_stype_fld_readonly_state a d) y \<Longrightarrow>
   vpa_mutability_stype_fld_readonly_state a d \<noteq> LostQ \<Longrightarrow> link P x y d"
  by (cases a; cases d; auto simp: valid_pal_def vpa_defs)

lemma env_tag:
  "vars_ok P L g r \<Longrightarrow> gget g x = Some a \<Longrightarrow> gget r x = Some (Iot i) \<Longrightarrow> tag P (fst a) (L i)"
  unfolding vars_ok_def by blast
lemma lift_env:
  "config t g r h \<Longrightarrow> vars_ok P L g r \<Longrightarrow> keeps L h M \<Longrightarrow> vars_ok P M g r"
  unfolding vars_ok_def keeps_def by (metis wf_config_value_dom)
lemma mark_sub:
  "marked P L v a \<Longrightarrow> qualified_type_subtype t a b \<Longrightarrow> marked P L v b"
  unfolding marked_def by (metis qualified_type_subtype_q_subtype tag_sub)
lemma mark_update:
  "vars_ok P L g r \<Longrightarrow> gget g x = Some a \<Longrightarrow> marked P L v a \<Longrightarrow> vars_ok P L g (r[x := v])"
  unfolding vars_ok_def marked_def
  by (metis update_diff update_same gget_dom length_list_update option.inject)
lemma marked_args:
  assumes w: "config t g r h" and env: "vars_ok P L g r" and vs: "lookup_list r xs = Some vs"
    and ts: "lookup_list g xs = Some ts"
  shows "list_all2 (marked P L) vs ts"
proof -
  have "length r = length g" using w unfolding config_def by simp
  then have "list_all2 (marked P L) r g" using env
    unfolding list_all2_conv_all_nth marked_def
    apply (auto)
    subgoal for n i by (rule env_tag[OF env, where x=n]; simp add: gget_def)
    done
  then show ?thesis using ts vs by (rule lookup_pairs)
qed
lemma graph_link:
  "graph_ok P L t h \<Longrightarrow> gget h i = Some u \<Longrightarrow> field_lookup t (snd (rt_type u)) f d \<Longrightarrow>
   gget (fields_map u) f = Some (Iot j) \<Longrightarrow> link P (L i) (L j) (mutability (ftype d))"
  unfolding graph_ok_def by blast
lemma at_base:
  "config t g r h \<Longrightarrow> gget g x = Some a \<Longrightarrow> gget r x = Some (Iot i) \<Longrightarrow> gget h i = Some u \<Longrightarrow>
    base_subtype t (snd (rt_type u)) (snd a)"
  by (rule runtime_value_base_subtype; simp only: r_basetype_def r_type_def; metis option.simps(9))
lemma expr_mark:
  assumes p: "valid_pal P" and w: "config t g r h" and graph: "graph_ok P L t h" and env: "vars_ok P L g r"
    and safe: "readonly_scope m" and et: "expr_has_type t g m e a" and ev: "eval_expr t r h e v OK r h"
  shows "marked P L v a"
proof (unfold marked_def, intro allI impI)
  fix j assume eq: "v = Iot j"
  show "tag P (fst a) (L j)"
    apply (insert et ev[unfolded eq])
    apply (erule expr_has_type.cases; erule eval_expr.cases)
    by (auto simp: field_view_def safe intro: env_tag[OF env] tag_read[OF p] graph_link[OF graph] field_inheritance_subtyping at_base[OF w])
qed

fun color where
  "color P Mut_c = hi P"
| "color P Imm_c = lo P"
| "color P RDM_c = orig P"
lemma init_link:
  "valid_pal P \<Longrightarrow> vpa_mutability_bound (bound_q_of b) d = bound_q_of b \<Longrightarrow>
   tag P x y \<Longrightarrow> qsub x (view b p) \<Longrightarrow> qsub (view d p) (vpa_mutability_constructor_fld d f) \<Longrightarrow>
   link P (color P b) y f"
  by (cases b; cases d; cases f; auto simp: valid_pal_def vpa_defs qsub_def split: if_splits)
lemma init_links:
  assumes pal: "valid_pal P" and bd: "vpa_mutability_bound (bound_q_of b) d = bound_q_of b"
    and vs: "list_all2 (marked P L) xs ts"
    and ts: "list_all2 (qualified_type_subtype t) ts (map (adapt b) ps)"
    and ps: "list_all2 (\<lambda>p f. qualified_type_subtype t (adapt d p) (init_type d f)) ps fs"
  shows "list_all2 (\<lambda>v f. \<forall>j. v = Iot j \<longrightarrow> link P (color P b) (L j) (mutability (ftype f))) xs fs"
proof -
  have "list_all2 (\<lambda>x p. \<exists>a. marked P L x a \<and> qualified_type_subtype t a (adapt b p)) xs ps"
    by (rule list_all2_trans[OF _ vs ts[unfolded list_all2_map2]]) blast
  then show ?thesis using ps
    apply (rule list_all2_trans[rotated 1])
    apply (elim exE conjE, intro allI impI)
    apply (drule qualified_type_subtype_q_subtype)+
    by (simp only: adapt_def fst_conv marked_def; metis init_link[OF pal bd])
qed

end
