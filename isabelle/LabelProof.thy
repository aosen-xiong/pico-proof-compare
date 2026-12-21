theory LabelProof imports LabelCall begin

lemma ctx_preserved:
  assumes w: "config t g r h" and ht: "stmt_typing t g m a z" and ev: "eval_stmt t r h a OK s j"
    and ctx: "ctx_ok P r h"
  shows "ctx_ok P s j"
  using extract_receiver_from_wf_config[OF w] receiver_fixed[OF ht ev] ctx
    eval_stmt_preserves_r_muttype_backwards[OF ev] unfolding ctx_ok_def by (metis option.inject)
lemma compose_keep:
  "keeps L h M \<Longrightarrow> keeps M j N \<Longrightarrow> length h \<le> length j \<Longrightarrow> keeps L h N"
  unfolding keeps_def by (metis less_le_trans)
lemma compose_guard:
  "keeps L h M \<Longrightarrow> guards P L t m h j \<Longrightarrow> guards P M t m j k \<Longrightarrow> guards P L t m h k"
  unfolding keeps_def guards_def unchanged_def by (metis gget_dom)
lemma restore_guard:
  "scope_sub s m \<Longrightarrow> guards (enter P x) (Suc \<circ> L) t s h j \<Longrightarrow> guards P L t m h j"
  unfolding guards_def by (simp add: enter_def; blast intro: concrete_assignability_submethod)
lemma local_vars:
  "config t g r h \<Longrightarrow> vars_ok P L g r \<Longrightarrow> vars_ok P L (g @ [a]) (r @ [Null_a])"
  unfolding vars_ok_def config_def by (metis appended gget_dom not_less_iff_gr_or_eq pvalue.distinct)
lemma assigned:
  "valid_pal P \<Longrightarrow> config t g r h \<Longrightarrow> graph_ok P L t h \<Longrightarrow> vars_ok P L g r \<Longrightarrow> readonly_scope m \<Longrightarrow>
   stmt_typing t g m (SVarAss x e) z \<Longrightarrow> eval_expr t r h e v OK r h \<Longrightarrow> vars_ok P L z (r[x := v])"
  by (erule stmt_typing.cases; simp_all; meson expr_mark mark_update mark_sub)

lemma preserve_labels:
  "eval_stmt t r h a k s j \<Longrightarrow> k = OK \<Longrightarrow> config t g r h \<Longrightarrow> stmt_typing t g m a z \<Longrightarrow> readonly_scope m \<Longrightarrow>
   valid_pal P \<Longrightarrow> graph_ok P L t h \<Longrightarrow> vars_ok P L g r \<Longrightarrow> ctx_ok P r h \<Longrightarrow>
   \<exists>M. keeps L h M \<and> graph_ok P M t j \<and> vars_ok P M z s \<and> guards P L t m h j"
proof (induction arbitrary: g m z P L rule: eval_stmt.induct)
  case ev_skip
  have eq: "z=g" using ev_skip.prems(3) by (cases rule: stmt_typing.cases) auto
  show ?case apply (rule exI[where x=L])
    using ev_skip.prems(6,7) by (auto simp: eq keeps_def guards_def intro: same_heap)
next
  case ev_local
  show ?case apply (rule exI[where x=L])
    using ev_local.prems(3,6,7,2) by (cases rule: stmt_typing.cases) (auto simp: keeps_def guards_def intro: same_heap local_vars)
next
  case ev_assign
  note vars = assigned[OF ev_assign.prems(5,2,6,7,4,3) ev_assign.hyps(2)]
  show ?case apply (rule exI[where x=L]) using vars ev_assign.prems(6) by (auto simp: keeps_def guards_def intro: same_heap)
next
  case ev_write
  note out = write_labels[OF ev_write.prems(5,2,6,7,4,3) ev_write.hyps(1,2,5)]
  show ?case apply (rule exI[where x=L]) using out ev_write.prems(7) by (auto simp: keeps_def)
next
  case ev_new
  note out = create_labels[OF ev_new.prems(5,2,6,7,8,3) ev_new.hyps]
  show ?case using out unfolding guards_def by (blast intro: same_append)
next
  case (ev_call r y i h c n d xs vs s j v x)
  note w = ev_call.prems(2)
  note ht = ev_call.prems(3)
  note facts = ev_call.hyps(1,2,3,4)
  note sc = runtime_scope[OF w ht ev_call.hyps(1,2,3)]
  note cfg = runtime_frame[OF w ht facts]
  obtain e where wf: "wf_method t e d" using typed_call_target[OF w ht facts] by blast
  obtain b a where body: "stmt_typing t (initial_env (msignature d)) (mscope (msignature d)) (mbody_stmt (mbody d)) b"
    and ret: "gget b (mreturn (mbody d)) = Some a" and sub: "qualified_type_subtype t a (mret (msignature d))"
    using wf unfolding wf_method_def Let_def by blast
  let ?Q = "enter P (L i)"
  obtain N where keep: "keeps (Suc \<circ> L) h N" and graph: "graph_ok ?Q N t j"
    and vars: "vars_ok ?Q N b s" and guard: "guards ?Q (Suc \<circ> L) t (mscope (msignature d)) h j"
    using ev_call.IH[OF refl cfg body readonly_state_submethod[OF ev_call.prems(4) sc]
      enter_valid[OF ev_call.prems(5)] lift_graph[OF ev_call.prems(6)]
      enter_env[OF w ev_call.prems(6,7,4) ht facts] call_ctx[OF ev_call.prems(6)]] by blast
  have mark: "marked ?Q N v a" using vars ret ev_call.hyps(6) unfolding marked_def vars_ok_def by blast
  note out = call_env[OF w ev_call.prems(6,7,4) ht facts keep mark_sub[OF mark sub]]
  show ?case using out lower_keeps[OF keep, where i=i] lower_graph[OF graph] restore_guard[OF sc guard] by blast
next
  case (ev_seq r h a s j b k u l)
  obtain y where t1: "stmt_typing t g m a y" and t2: "stmt_typing t y m b z"
    using ev_seq.prems(3) by (elim seq_typed) blast
  note w = ev_seq.prems(2)
  note ev = ev_seq.hyps(1)
  obtain M where keep: "keeps L h M" and graph: "graph_ok P M t j" and vars: "vars_ok P M y s"
    and guard: "guards P L t m h j" using ev_seq.IH(1)[OF refl w t1 ev_seq.prems(4,5,6,7,8)] by blast
  show ?case using ev_seq.IH(2)[OF ev_seq.prems(1) preservation_pico[OF w t1 ev] t2 ev_seq.prems(4,5)
    graph vars ctx_preserved[OF w t1 ev ev_seq.prems(8)]] compose_keep[OF keep _ heap_grows[OF ev]]
    compose_guard[OF keep guard] by blast
qed auto

end
