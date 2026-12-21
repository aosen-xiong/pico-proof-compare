theory Qualifiers
  imports Main
begin

datatype qualifier = MutQ | ImmQ | RDMQ | ROQ | LostQ | BotQ
datatype field_q = Mut_f | Imm_f | RDM_f | RO_f
datatype bound_q = Mut_c | Imm_c | RDM_c
datatype runtime_q = Mut_r | Imm_r
datatype assignability = Assignable | RDA | Final

definition qsub :: "qualifier \<Rightarrow> qualifier \<Rightarrow> bool" where
  "qsub x y \<longleftrightarrow> (x = y \<and> x \<noteq> LostQ) \<or> y = ROQ \<or> x = BotQ"

lemma lost_subtype_refl: "\<not> qsub LostQ LostQ"
  by (simp add: qsub_def)

lemma q_subtype_trans: "qsub x y \<Longrightarrow> qsub y z \<Longrightarrow> qsub x z"
  by (auto simp: qsub_def)

end
