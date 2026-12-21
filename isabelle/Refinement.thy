theory Refinement imports Typing begin

abbreviation view where "view b \<equiv> vpa_mutability_qq_abstract_state (bound_q_of b)"
abbreviation recv where "recv a \<equiv> fst (mreceiver a)"
abbreviation result_q where "result_q a \<equiv> fst (mret a)"
abbreviation param where "param a i \<equiv> fst (mparams a ! i)"
abbreviation concrete where "concrete q \<equiv> q \<in> {MutQ,ImmQ,RDMQ,BotQ}"

lemma method_signature_refinement_scope_eq:
  "refines t a c \<Longrightarrow> mscope a = mscope c"
  by (induction rule: refines.induct) (auto simp: compatible_def)
lemma method_signature_refinement_params_length:
  "refines t a c \<Longrightarrow> length (mparams a) = length (mparams c)"
  by (induction rule: refines.induct) (auto simp: compatible_def dest: list_all2_lengthD)
lemma method_signature_refinement_receiver_base:
  "refines t a c \<Longrightarrow> snd (mreceiver a) < length t \<Longrightarrow> base_subtype t (snd (mreceiver a)) (snd (mreceiver c))"
  by (induction rule: refines.induct) (meson base_refl base_trans base_subtype_domain)+

text \<open>Reflexive closure is used only for the auxiliary path summary.
  In particular a reflexive signature path can preserve Lost.\<close>
definition below where "below x y \<longleftrightarrow> x = y \<or> x = BotQ \<or> y = ROQ"
lemma lift_below: "qsub x y \<Longrightarrow> below x y"
  by (auto simp: qsub_def below_def)
lemma compose_in:
  "below (view b y) x \<Longrightarrow> below (view d z) y \<Longrightarrow> below (view (if d = RDM_c then b else d) z) x"
  by (cases b; cases d; auto simp: below_def vpa_defs split: if_splits)
lemma compose_out:
  "below x (view b y) \<Longrightarrow> below y (view d z) \<Longrightarrow> below x (view (if d = RDM_c then b else d) z)"
  by (cases b; cases d; auto simp: below_def vpa_defs split: if_splits)

definition summary where
  "summary b a c \<longleftrightarrow> below (result_q a) (view b (result_q c)) \<and>
    below (view b (recv c)) (recv a) \<and>
    (\<forall>i < length (mparams a). below (view b (param c i)) (param a i))"
lemma summarize: "refines t a c \<Longrightarrow> \<exists>b. summary b a c"
proof (induction rule: refines.induct)
  case (same a)
  show ?case by (rule exI[of _ RDM_c]) (simp add: summary_def below_def vpa_defs)
next
  case (overrides a b c)
  show ?case
    using overrides.hyps(4) unfolding compatible_def summary_def list_all2_conv_all_nth
    by (intro exI[of _ b], elim conjE, intro conjI allI impI;
        force simp: adapt_def dest: qualified_type_subtype_q_subtype lift_below)
next
  case (chain a m c)
  obtain b d where h: "summary b a m" "summary d m c" using chain.IH by blast
  have len: "length (mparams a) = length (mparams m)"
    using chain.hyps(1) by (rule method_signature_refinement_params_length)
  show ?case using h unfolding summary_def
    by (intro exI[of _ "if d = RDM_c then b else d"], simp only: len, meson compose_in compose_out)
qed

lemma override_qualifier_rdm_or_bot_backwards:
  "qsub (view b p) x \<Longrightarrow> x \<in> {RDMQ,BotQ} \<Longrightarrow> p \<in> {RDMQ,BotQ}"
  by (cases b; auto simp: adapt_def vpa_defs qsub_def split: if_splits)
lemma override_parameter_rdm_or_bot_backwards:
  "qualified_type_subtype t (adapt b p) x \<Longrightarrow> fst x \<in> {RDMQ,BotQ} \<Longrightarrow> fst p \<in> {RDMQ,BotQ}"
  by (drule qualified_type_subtype_q_subtype, cases b; auto simp: adapt_def vpa_defs qsub_def split: if_splits)
lemma override_parameter_bot_backwards:
  "qualified_type_subtype t (adapt b p) x \<Longrightarrow> fst x = BotQ \<Longrightarrow> fst p = BotQ"
  by (drule qualified_type_subtype_q_subtype, cases b; auto simp: adapt_def vpa_defs qsub_def split: if_splits)
lemma override_rdm_return_to_mut_rdm_parameter_requires_parent_bot:
  "qualified_type_subtype t x (adapt b y) \<Longrightarrow> fst y = RDMQ \<Longrightarrow> fst x = MutQ \<Longrightarrow>
   qualified_type_subtype t (adapt b p) a \<Longrightarrow> fst a = RDMQ \<Longrightarrow> fst p = BotQ"
  by (drule qualified_type_subtype_q_subtype, drule qualified_type_subtype_q_subtype, cases b; auto simp: adapt_def vpa_defs qsub_def split: if_splits)
lemma override_return_concrete_or_rdm_or_bot:
  "qsub x (view b p) \<Longrightarrow> concrete p \<Longrightarrow> concrete x"
  by (cases b; auto simp: adapt_def vpa_defs qsub_def split: if_splits)
lemma override_return_bot:
  "qsub x (view b BotQ) \<Longrightarrow> x = BotQ"
  by (cases b; auto simp: adapt_def vpa_defs qsub_def split: if_splits)
lemma override_return_mut_or_bot:
  "qsub x (view b MutQ) \<Longrightarrow> x \<in> {MutQ,BotQ}"
  by (cases b; auto simp: adapt_def vpa_defs qsub_def split: if_splits)
lemma subtype_mut_or_bot:
  "qualified_type_subtype t x p \<Longrightarrow> fst p = MutQ \<Longrightarrow> fst x \<in> {MutQ,BotQ}"
  by (drule qualified_type_subtype_q_subtype, auto simp: adapt_def vpa_defs qsub_def split: if_splits)
lemma subtype_concrete_or_rdm_or_bot:
  "qualified_type_subtype t x p \<Longrightarrow> concrete (fst p) \<Longrightarrow> concrete (fst x)"
  by (drule qualified_type_subtype_q_subtype, auto simp: adapt_def vpa_defs qsub_def split: if_splits)
lemma endpoints:
  "refines t a c \<Longrightarrow> \<exists>b. below (result_q a) (view b (result_q c)) \<and> below (view b (recv c)) (recv a)"
  unfolding summary_def using summarize[of t a c] unfolding summary_def by blast
lemma parameter_view:
  "refines t a c \<Longrightarrow> gget (mparams a) i = Some x \<Longrightarrow> gget (mparams c) i = Some y \<Longrightarrow>
   \<exists>b. below (result_q a) (view b (result_q c)) \<and> below (view b (fst y)) (fst x)"
  by (drule summarize, unfold summary_def gget_def, auto split: if_splits; blast)
lemma method_signature_refinement_ro_receiver:
  "refines t a c \<Longrightarrow> recv c = ROQ \<Longrightarrow> recv a = ROQ"
  by (drule endpoints, elim exE, rename_tac qqq, case_tac qqq; auto simp: below_def vpa_defs split: if_splits)
lemma method_signature_refinement_mut_receiver:
  "refines t a c \<Longrightarrow> recv c = MutQ \<Longrightarrow> recv a \<in> {MutQ,ROQ}"
  by (drule endpoints, elim exE, rename_tac qqq, case_tac qqq; auto simp: below_def vpa_defs split: if_splits)
lemma method_signature_refinement_receiver_rdm_or_bot:
  "refines t a c \<Longrightarrow> recv a \<in> {RDMQ,BotQ} \<Longrightarrow> recv c \<in> {RDMQ,BotQ}"
  by (drule endpoints, elim exE, rename_tac qqq, case_tac qqq; auto simp: below_def vpa_defs split: if_splits)
lemma method_signature_refinement_return_concrete_or_rdm_or_bot:
  "refines t a c \<Longrightarrow> concrete (result_q c) \<Longrightarrow> concrete (result_q a)"
  by (drule endpoints, elim exE, rename_tac qqq, case_tac qqq; auto simp: below_def vpa_defs split: if_splits)
lemma method_signature_refinement_return_bot:
  "refines t a c \<Longrightarrow> result_q c = BotQ \<Longrightarrow> result_q a = BotQ"
  by (drule endpoints, elim exE, rename_tac qqq, case_tac qqq; auto simp: below_def vpa_defs split: if_splits)
lemma method_signature_refinement_return_mut_or_bot:
  "refines t a c \<Longrightarrow> result_q c = MutQ \<Longrightarrow> result_q a \<in> {MutQ,BotQ}"
  by (drule endpoints, elim exE, rename_tac qqq, case_tac qqq; auto simp: below_def vpa_defs split: if_splits)
lemma method_signature_refinement_return_imm_or_bot:
  "refines t a c \<Longrightarrow> result_q c = ImmQ \<Longrightarrow> result_q a \<in> {ImmQ,BotQ}"
  by (drule endpoints, elim exE, rename_tac qqq, case_tac qqq; auto simp: below_def vpa_defs split: if_splits)
lemma method_signature_refinement_from_rdm_receiver_shape:
  "refines t a c \<Longrightarrow> result_q c = RDMQ \<Longrightarrow> recv c = RDMQ \<or> recv c = ROQ \<Longrightarrow>
   (result_q a = MutQ \<longrightarrow> recv a \<in> {MutQ,ROQ}) \<and> (result_q a = RDMQ \<longrightarrow> recv a = RDMQ \<or> recv a = ROQ)"
  by (drule endpoints, elim exE, rename_tac qqq, case_tac qqq; auto simp: below_def vpa_defs split: if_splits)
lemma method_signature_refinement_parameter_rdm_or_bot:
  "refines t a c \<Longrightarrow> gget (mparams a) i = Some x \<Longrightarrow> gget (mparams c) i = Some y \<Longrightarrow>
   fst x \<in> {RDMQ,BotQ} \<Longrightarrow> fst y \<in> {RDMQ,BotQ}"
  by (drule (2) parameter_view, elim exE, rename_tac qqq, case_tac qqq; auto simp: below_def vpa_defs split: if_splits)
lemma method_signature_refinement_parameter_bot_backwards:
  "refines t a c \<Longrightarrow> gget (mparams a) i = Some x \<Longrightarrow> gget (mparams c) i = Some y \<Longrightarrow>
   fst x = BotQ \<Longrightarrow> fst y = BotQ"
  by (drule (2) parameter_view, elim exE, rename_tac qqq, case_tac qqq; auto simp: below_def vpa_defs split: if_splits)
lemma method_signature_refinement_mut_return_rdm_parameter_parent_bot:
  "refines t a c \<Longrightarrow> gget (mparams a) i = Some x \<Longrightarrow> gget (mparams c) i = Some y \<Longrightarrow>
   result_q c = RDMQ \<Longrightarrow> result_q a = MutQ \<Longrightarrow> fst x = RDMQ \<Longrightarrow> fst y = BotQ"
  by (drule (2) parameter_view, elim exE, rename_tac qqq, case_tac qqq; auto simp: below_def vpa_defs split: if_splits)
lemma method_signature_refinement_mut_from_rdm_has_ro_receiver:
  "refines t a c \<Longrightarrow> no_mutable_roots a \<Longrightarrow> result_q c = RDMQ \<Longrightarrow> recv c = RDMQ \<or> recv c = ROQ \<Longrightarrow>
   result_q a = MutQ \<Longrightarrow> recv a = ROQ"
  by (drule (2) method_signature_refinement_from_rdm_receiver_shape, auto simp: no_mutable_roots_def)

end
