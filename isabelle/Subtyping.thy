theory Subtyping imports Helpers begin

definition scope_sub where
  "scope_sub a b \<longleftrightarrow> a = b \<or> b = AbstractState \<or> a = TransitiveState"

lemma concrete_assignability_submethod:
  "strict_scope b \<Longrightarrow> scope_sub a b \<Longrightarrow> strict_scope a"
  by (auto simp: strict_scope_def scope_sub_def)
lemma readonly_state_submethod:
  "readonly_scope b \<Longrightarrow> scope_sub a b \<Longrightarrow> readonly_scope a"
  by (auto simp: readonly_scope_def scope_sub_def)

definition parent_lookup where
  "parent_lookup ct c = Option.bind (find_class ct c) (parent_class \<circ> csig)"

inductive base_subtype :: "class_table \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" for ct where
  base_refl: "c < length ct \<Longrightarrow> base_subtype ct c c"
| base_trans: "base_subtype ct c d \<Longrightarrow> base_subtype ct d e \<Longrightarrow> base_subtype ct c e"
| base_extends: "c < length ct \<Longrightarrow> d < length ct \<Longrightarrow> parent_lookup ct c = Some d
   \<Longrightarrow> base_subtype ct c d"

inductive qualified_type_subtype :: "class_table \<Rightarrow> qualified_type \<Rightarrow> qualified_type \<Rightarrow> bool" for ct where
  qtype_sub: "snd a < length ct \<Longrightarrow> snd b < length ct \<Longrightarrow> qsub (fst a) (fst b) \<Longrightarrow>
    base_subtype ct (snd a) (snd b) \<Longrightarrow> qualified_type_subtype ct a b"
| qtype_trans: "qualified_type_subtype ct a b \<Longrightarrow> qualified_type_subtype ct b c \<Longrightarrow>
    qualified_type_subtype ct a c"
| qtype_refl: "snd a < length ct \<Longrightarrow> fst a \<noteq> LostQ \<Longrightarrow> qualified_type_subtype ct a a"

lemma qualified_type_subtype_base_subtype:
  "qualified_type_subtype ct a b \<Longrightarrow> base_subtype ct (snd a) (snd b)"
  by (induction rule: qualified_type_subtype.induct) (auto intro: base_refl base_trans)
lemma qualified_type_subtype_q_subtype:
  "qualified_type_subtype ct a b \<Longrightarrow> qsub (fst a) (fst b)"
  by (induction rule: qualified_type_subtype.induct) (auto simp: qsub_def)
lemma base_subtype_domain:
  "base_subtype ct c d \<Longrightarrow> c < length ct \<and> d < length ct"
  by (induction rule: base_subtype.induct) auto

end
