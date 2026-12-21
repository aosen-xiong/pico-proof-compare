theory Bigstep imports Runtime begin

inductive eval_stmt :: "class_table \<Rightarrow> r_env \<Rightarrow> pheap \<Rightarrow> stmt \<Rightarrow> outcome \<Rightarrow> r_env \<Rightarrow> pheap \<Rightarrow> bool" for t where
  ev_skip: "eval_stmt t r h SSkip OK r h"
| ev_local: "gget r x = None \<Longrightarrow> eval_stmt t r h (SLocal a x) OK (r @ [Null_a]) h"
| ev_assign: "gget r x = Some old \<Longrightarrow> eval_expr t r h e v OK r h \<Longrightarrow>
    eval_stmt t r h (SVarAss x e) OK (r[x := v]) h"
| ev_assign_null: "gget r x = Some old \<Longrightarrow> eval_expr t r h e v NPE r h \<Longrightarrow>
    eval_stmt t r h (SVarAss x e) NPE r h"
| ev_write: "gget r x = Some (Iot i) \<Longrightarrow> gget h i = Some u \<Longrightarrow> gget (fields_map u) f = Some old \<Longrightarrow>
    sf_assignability_rel t (snd (rt_type u)) f a \<Longrightarrow> gget r y = Some v \<Longrightarrow>
    vpa_assignability (runtime_q_of (fst (rt_type u))) a = Assignable \<Longrightarrow>
    eval_stmt t r h (SFldWrite x f y) OK r (update_field h i f v)"
| ev_write_null: "gget r x = Some Null_a \<Longrightarrow> eval_stmt t r h (SFldWrite x f y) NPE r h"
| ev_final: "gget r x = Some (Iot i) \<Longrightarrow> gget h i = Some u \<Longrightarrow> gget (fields_map u) f = Some old \<Longrightarrow>
    sf_assignability_rel t (snd (rt_type u)) f a \<Longrightarrow> gget r y = Some v \<Longrightarrow>
    vpa_assignability (runtime_q_of (fst (rt_type u))) a = Final \<Longrightarrow>
    eval_stmt t r h (SFldWrite x f y) MUTATIONEXP r h"
| ev_new: "gget r 0 = Some (Iot i) \<Longrightarrow> lookup_list r xs = Some vs \<Longrightarrow> r_muttype h i = Some q \<Longrightarrow>
    eval_stmt t r h (SNew x b c xs) OK (r[x := Iot (length h)])
      (h @ [Obj (vpa_mutability_object_creation q b,c) vs])"
| ev_call: "gget r y = Some (Iot i) \<Longrightarrow> r_basetype h i = Some c \<Longrightarrow> find_method t c n d \<Longrightarrow>
    lookup_list r xs = Some vs \<Longrightarrow> eval_stmt t (Iot i # vs) h (mbody_stmt (mbody d)) OK s j \<Longrightarrow>
    gget s (mreturn (mbody d)) = Some v \<Longrightarrow> eval_stmt t r h (SCall x n y xs) OK (r[x := v]) j"
| ev_call_null: "gget r y = Some Null_a \<Longrightarrow> eval_stmt t r h (SCall x n y xs) NPE r h"
| ev_call_error: "gget r y = Some (Iot i) \<Longrightarrow> r_basetype h i = Some c \<Longrightarrow> find_method t c n d \<Longrightarrow>
    lookup_list r xs = Some vs \<Longrightarrow> eval_stmt t (Iot i # vs) h (mbody_stmt (mbody d)) k s j \<Longrightarrow>
    k \<noteq> OK \<Longrightarrow> eval_stmt t r h (SCall x n y xs) k s j"
| ev_seq: "eval_stmt t r h a OK s j \<Longrightarrow> eval_stmt t s j b k u l \<Longrightarrow> eval_stmt t r h (SSeq a b) k u l"
| ev_stop: "eval_stmt t r h a k s j \<Longrightarrow> k \<noteq> OK \<Longrightarrow> eval_stmt t r h (SSeq a b) k s j"

inductive_cases inv0: "eval_stmt t r h (SSkip) k s j"
inductive_cases inv1: "eval_stmt t r h (SLocal a x) k s j"
inductive_cases inv2: "eval_stmt t r h (SVarAss x e) k s j"
inductive_cases inv3: "eval_stmt t r h (SFldWrite x f y) k s j"
inductive_cases inv4: "eval_stmt t r h (SNew x b c xs) k s j"
inductive_cases inv5: "eval_stmt t r h (SCall x n y xs) k s j"
inductive_cases inv6: "eval_stmt t r h (SSeq a b) k s j"

lemma eval_stmt_deterministic:
  "eval_stmt t r h a k s j \<Longrightarrow> eval_stmt t r h a l u m \<Longrightarrow> k = l \<and> s = u \<and> j = m"
  apply (induction arbitrary: l u m rule: eval_stmt.induct; rotate_tac -1; (erule inv0 | erule inv1 | erule inv2 | erule inv3 | erule inv4 | erule inv5 | erule inv6))
  apply (metis eval_expr_deterministic sf_assignability_deterministic_rel find_method_with_name_deterministic outcome.distinct assignability.distinct option.inject pvalue.inject pvalue.distinct)+
  done

lemma old_slot:
  "gget h i = Some (Obj a vs) \<Longrightarrow> \<exists>ws. gget (update_field h j f v) i = Some (Obj a ws)"
  by (cases "i = j") (auto simp: update_field_def gget_def nth_list_update split: if_splits)

lemma preserve_heap_all:
  "eval_stmt t r h s k u j \<Longrightarrow> gget h i = Some (Obj a vs) \<Longrightarrow> \<exists>ws. gget j i = Some (Obj a ws)"
  by (induction arbitrary: vs rule: eval_stmt.induct; metis old_slot gget_dom heap_extension_preserves_objects)

lemma runtime_preserves_r_type_heap:
  "gget h i = Some (Obj a vs) \<Longrightarrow> eval_stmt t r h s OK u j \<Longrightarrow> \<exists>ws. gget j i = Some (Obj a ws)"
  by (meson preserve_heap_all)

end
