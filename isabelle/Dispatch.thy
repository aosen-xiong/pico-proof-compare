theory Dispatch imports Refinement begin

lemma method_lookup_wf_class:
  assumes w: "wf_class_table t" and "c < length t" and d: "find_class t c = Some u"
      and h: "a \<in> set (cmethods (cbody u))"
  shows "wf_method t c a"
  using class_at[OF w d] h
  by (auto simp: wf_class_def Let_def find_class_cname_consistent[OF w d] list_all_iff split: option.splits)

lemma method_member: "gget_method xs n = Some a \<Longrightarrow> a \<in> set xs"
  by (auto simp: gget_method_def find_Some_iff)

lemma method_lookup_in_wellformed_inherited:
  assumes w: "wf_class_table t" and "c < length t" and h: "find_method t c n a"
  shows "\<exists>e u. base_subtype t c e \<and> find_class t e = Some u \<and> a \<in> set (cmethods (cbody u)) \<and> wf_method t e a"
  using h assms(2)
proof (induction rule: find_method.induct)
  case (here c d n a)
  show ?case using here w by (meson base_refl method_member method_lookup_wf_class)
next
  case (above c d n p a)
  have lt: "p < c" using parent_implies_strict_ordering w above by blast
  have dom: "p < length t" using lt above.prems by simp
  have sub: "base_subtype t c p"
    by (rule base_extends[OF above.prems dom]) (simp add: parent_lookup_def above.hyps)
  show ?case using above.IH[OF dom] sub by (meson base_trans)
qed

lemma method_inheritance_exists:
  assumes w: "wf_class_table t" and sub: "base_subtype t c p" and h: "find_method t p n a"
  shows "\<exists>b. find_method t c n b"
  using sub h
proof (induction arbitrary: a rule: base_subtype.induct)
  case (base_extends c p)
  obtain d where d: "find_class t c = Some d" "parent_class (csig d) = Some p"
    using base_extends.hyps(3) by (auto simp: parent_lookup_def bind_eq_Some_conv)
  show ?case using d base_extends.prems
    by (cases "gget_method (cmethods (cbody d)) n") (meson here above)+
qed blast+

lemma method_signature_refines_subtype:
  assumes w: "wf_class_table t" and sub: "base_subtype t c p"
    and x: "find_method t c n a" and y: "find_method t p n b"
  shows "refines t (msignature a) (msignature b)"
  using sub x y
proof (induction arbitrary: a b rule: base_subtype.induct)
  case (base_refl c)
  then show ?case by (metis find_method_with_name_deterministic same)
next
  case (base_trans c p e)
  obtain m where "find_method t p n m"
    using method_inheritance_exists[OF w base_trans.hyps(2) base_trans.prems(2)] by blast
  then show ?case using base_trans.IH base_trans.prems by (meson chain)
next
  case (base_extends c p)
  obtain d where d: "find_class t c = Some d" "parent_class (csig d) = Some p"
    using base_extends.hyps(3) by (auto simp: parent_lookup_def bind_eq_Some_conv)
  show ?case
  proof (cases "gget_method (cmethods (cbody d)) n")
    case None
    have "find_method t c n b" using above d None base_extends.prems by blast
    then show ?thesis by (metis base_extends.prems(1) find_method_with_name_deterministic same)
  next
    case (Some m)
    have ma: "m = a" using here[OF d(1) Some] base_extends.prems(1) by (rule find_method_with_name_deterministic)
    have wa: "wf_method t c a" using method_lookup_wf_class[OF w base_extends.hyps(1) d(1) method_member[OF Some]] ma by simp
    obtain e where e: "base_subtype t p e" "wf_method t e b"
      using method_lookup_in_wellformed_inherited[OF w base_extends.hyps(2) base_extends.prems(2)] by blast
    have bd: "class_bound t c = Some (class_qualifier (csig d))" by (simp add: class_bound_def d)
    have name: "mname (msignature a) = n" using base_extends.prems(1) by (rule find_method_with_name_consistent)
    show ?thesis
    proof (rule overrides[where b="class_qualifier (csig d)"])
      show "class_bound t (snd (mreceiver (msignature a))) = Some (class_qualifier (csig d))"
        by (simp add: wf_method_receiver_class[OF wa] bd)
      show "base_subtype t (snd (mreceiver (msignature a))) (snd (mreceiver (msignature b)))"
        unfolding wf_method_receiver_class[OF wa] wf_method_receiver_class[OF e(2)]
        by (rule base_trans[OF base_subtype.base_extends[OF base_extends.hyps] e(1)])
      show "wf_senv t (initial_env (msignature a))"
        using wa unfolding wf_method_def Let_def by (blast dest: stmt_typing_wf_env)
      show "compatible t (class_qualifier (csig d)) (msignature a) (msignature b)"
        using wa d bd base_extends.prems(2) unfolding wf_method_def Let_def name by blast
    qed
  qed
qed

end
