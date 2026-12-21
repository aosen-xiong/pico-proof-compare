theory Lookup imports Subtyping begin

inductive collect_fields :: "class_table \<Rightarrow> nat \<Rightarrow> field_def list \<Rightarrow> bool" for t where
  missing: "find_class t c = None \<Longrightarrow> collect_fields t c []"
| root: "find_class t c = Some d \<Longrightarrow> parent_class (csig d) = None \<Longrightarrow> collect_fields t c []"
| inherit: "find_class t c = Some d \<Longrightarrow> parent_class (csig d) = Some p \<Longrightarrow>
    collect_fields t p xs \<Longrightarrow> collect_fields t c (xs @ cfields (cbody d))"

definition field_lookup where
  "field_lookup t c i f \<longleftrightarrow> (\<exists>xs. collect_fields t c xs \<and> gget xs i = Some f)"
abbreviation sf_def_rel where "sf_def_rel \<equiv> field_lookup"
definition sf_assignability_rel where
  "sf_assignability_rel t c i a \<longleftrightarrow> (\<exists>f. field_lookup t c i f \<and> fassign (ftype f) = a)"
definition sf_mutability_rel where
  "sf_mutability_rel t c i q \<longleftrightarrow> (\<exists>f. field_lookup t c i f \<and> mutability (ftype f) = q)"

lemma collect_fields_deterministic_rel:
  "collect_fields t c xs \<Longrightarrow> collect_fields t c ys \<Longrightarrow> xs = ys"
  by (induction arbitrary: ys rule: collect_fields.induct; rotate_tac -1; erule collect_fields.cases; metis option.inject option.distinct(1))
lemma field_lookup_deterministic_rel:
  "field_lookup t c i f \<Longrightarrow> field_lookup t c i g \<Longrightarrow> f = g"
  unfolding field_lookup_def by (metis collect_fields_deterministic_rel option.inject)
lemma field_inheritance_preserves_type:
  "find_class t c = Some d \<Longrightarrow> parent_class (csig d) = Some p \<Longrightarrow>
   field_lookup t p i f \<Longrightarrow> field_lookup t c i f"
  unfolding field_lookup_def
  by (elim exE conjE, drule (2) collect_fields.inherit, rule exI, rule conjI, assumption, auto simp: gget_def nth_append split: if_splits)
lemma field_inheritance_subtyping:
  "base_subtype t c d \<Longrightarrow> field_lookup t d i f \<Longrightarrow> field_lookup t c i f"
  by (induction rule: base_subtype.induct)
     (auto simp: parent_lookup_def bind_eq_Some_conv intro: field_inheritance_preserves_type)
lemmas sf_def_subtyping = field_inheritance_subtyping
lemma sf_assignability_subtyping:
  "base_subtype t c d \<Longrightarrow> sf_assignability_rel t d i a \<Longrightarrow> sf_assignability_rel t c i a"
  unfolding sf_assignability_rel_def by (metis sf_def_subtyping)
lemma sf_assignability_deterministic_rel:
  "sf_assignability_rel t c i a \<Longrightarrow> sf_assignability_rel t c i b \<Longrightarrow> a = b"
  unfolding sf_assignability_rel_def by (metis field_lookup_deterministic_rel)

definition constructor_def_lookup where
  "constructor_def_lookup t c = map_option (ctor \<circ> cbody) (find_class t c)"
abbreviation constructor_sig_lookup where "constructor_sig_lookup \<equiv> constructor_def_lookup"
lemma constructor_def_lookup_dom:
  "constructor_def_lookup t c = Some k \<Longrightarrow> c < length t"
  by (auto simp: constructor_def_lookup_def dest: find_class_dom)
lemmas constructor_sig_lookup_dom = constructor_def_lookup_dom
lemma constructor_sig_lookup_implies_def:
  "constructor_sig_lookup t c = Some k \<Longrightarrow> \<exists>d. constructor_def_lookup t c = Some d \<and> d = k"
  by simp

definition wf_stypeuse where
  "wf_stypeuse t q c \<longleftrightarrow> (\<exists>b. class_bound t c = Some b \<and> qsub (vpa_mutability_bound q b) q \<and> c < length t)"
definition wf_field where
  "wf_field t f \<longleftrightarrow> wf_stypeuse t (field_q_of (mutability (ftype f))) (f_base_type (ftype f))"
definition wf_senv where
  "wf_senv t s \<longleftrightarrow> 0 < length s \<and> list_all (\<lambda>a. wf_stypeuse t (fst a) (snd a)) s"
lemma senv_var_domain:
  "wf_senv t s \<Longrightarrow> gget s i = Some a \<Longrightarrow> snd a < length t"
  unfolding wf_senv_def wf_stypeuse_def by (elim conjE, drule (1) Forall_nth_error, auto)

definition gget_method where
  "gget_method xs m = List.find (\<lambda>d. mname (msignature d) = m) xs"
definition merge_methods where
  "merge_methods xs ys = ys @ filter (\<lambda>d. mname (msignature d) \<notin> (mname \<circ> msignature) ` set ys) xs"

inductive collect_methods :: "class_table \<Rightarrow> nat \<Rightarrow> method_def list \<Rightarrow> bool" for t where
  cm_missing: "find_class t c = None \<Longrightarrow> collect_methods t c []"
| cm_root: "find_class t c = Some d \<Longrightarrow> parent_class (csig d) = None \<Longrightarrow> c < length t \<Longrightarrow>
    collect_methods t c (cmethods (cbody d))"
| cm_inherit: "find_class t c = Some d \<Longrightarrow> parent_class (csig d) = Some p \<Longrightarrow> c < length t \<Longrightarrow>
    p < length t \<Longrightarrow> p < cname (csig d) \<Longrightarrow> collect_methods t p xs \<Longrightarrow>
    collect_methods t c (merge_methods xs (cmethods (cbody d)))"

inductive find_method :: "class_table \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> method_def \<Rightarrow> bool" for t where
  here: "find_class t c = Some d \<Longrightarrow> gget_method (cmethods (cbody d)) m = Some a \<Longrightarrow> find_method t c m a"
| above: "find_class t c = Some d \<Longrightarrow> gget_method (cmethods (cbody d)) m = None \<Longrightarrow>
    parent_class (csig d) = Some p \<Longrightarrow> find_method t p m a \<Longrightarrow> find_method t c m a"

lemma gget_method_name_consistent:
  "gget_method xs m = Some a \<Longrightarrow> mname (msignature a) = m"
  by (auto simp: gget_method_def find_Some_iff)
lemma find_method_with_name_consistent:
  "find_method t c m a \<Longrightarrow> mname (msignature a) = m"
  by (induction rule: find_method.induct) (auto dest: gget_method_name_consistent)
lemma find_method_with_name_deterministic:
  "find_method t c m a \<Longrightarrow> find_method t c m b \<Longrightarrow> a = b"
  by (induction arbitrary: b rule: find_method.induct; rotate_tac -1; erule find_method.cases; metis option.inject option.distinct(1))

end
