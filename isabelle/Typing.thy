theory Typing imports Lookup begin

definition field_view where
  "field_view s q f =
    ((if readonly_scope s then vpa_mutability_stype_fld_readonly_state
      else vpa_mutability_stype_fld_abstract_state) q (mutability (ftype f)), f_base_type (ftype f))"
definition call_view where
  "call_view s = (if readonly_scope s then vpa_mutability_tt_readonly_state else vpa_mutability_tt_abstract_state)"
definition slot_view where
  "slot_view s = (if strict_scope s then vpa_assignability_cs_ts else vpa_assignability)"

inductive expr_has_type :: "class_table \<Rightarrow> s_env \<Rightarrow> method_scope \<Rightarrow> expr \<Rightarrow> qualified_type \<Rightarrow> bool" for t g s where
  et_null: "wf_senv t g \<Longrightarrow> c < length t \<Longrightarrow> expr_has_type t g s ENull (q,c)"
| et_var: "wf_senv t g \<Longrightarrow> gget g x = Some a \<Longrightarrow> expr_has_type t g s (EVar x) a"
| et_field: "wf_senv t g \<Longrightarrow> gget g x = Some a \<Longrightarrow> field_lookup t (snd a) i f \<Longrightarrow>
    expr_has_type t g s (EField x i) (field_view s (fst a) f)"

definition adapt where
  "adapt b a = (vpa_mutability_qq_abstract_state (bound_q_of b) (fst a), snd a)"
definition compatible where
  "compatible t b u v \<longleftrightarrow> mname u = mname v \<and> mscope u = mscope v \<and>
   qualified_type_subtype t (mret u) (adapt b (mret v)) \<and>
   list_all2 (\<lambda>x y. qualified_type_subtype t (adapt b x) y) (mparams v) (mparams u) \<and>
   qsub (fst (adapt b (mreceiver v))) (fst (mreceiver u))"
abbreviation initial_env where "initial_env m \<equiv> mreceiver m # mparams m"
inductive refines :: "class_table \<Rightarrow> method_sig \<Rightarrow> method_sig \<Rightarrow> bool" for t where
  same: "refines t a a"
| overrides: "class_bound t (snd (mreceiver a)) = Some b \<Longrightarrow>
    base_subtype t (snd (mreceiver a)) (snd (mreceiver c)) \<Longrightarrow> wf_senv t (initial_env a) \<Longrightarrow>
    compatible t b a c \<Longrightarrow> refines t a c"
| chain: "refines t a b \<Longrightarrow> refines t b c \<Longrightarrow> refines t a c"

definition no_mutable_roots where
  "no_mutable_roots m \<longleftrightarrow> list_all (\<lambda>a. fst a \<in> {ROQ,LostQ,RDMQ,ImmQ}) (initial_env m)"

inductive stmt_typing :: "class_table \<Rightarrow> s_env \<Rightarrow> method_scope \<Rightarrow> stmt \<Rightarrow> s_env \<Rightarrow> bool" for t where
  st_skip: "wf_senv t g \<Longrightarrow> stmt_typing t g s SSkip g"
| st_local_var: "wf_senv t g \<Longrightarrow> wf_stypeuse t (fst a) (snd a) \<Longrightarrow> gget g x = None \<Longrightarrow>
    gget (g @ [a]) x = Some a \<Longrightarrow> stmt_typing t g s (SLocal a x) (g @ [a])"
| st_assign: "wf_senv t g \<Longrightarrow> expr_has_type t g s e a \<Longrightarrow> gget g 0 = Some r \<Longrightarrow> x \<noteq> 0 \<Longrightarrow>
    gget g x = Some b \<Longrightarrow> qualified_type_subtype t a b \<Longrightarrow> stmt_typing t g s (SVarAss x e) g"
| st_write: "wf_senv t g \<Longrightarrow> gget g x = Some a \<Longrightarrow> gget g y = Some b \<Longrightarrow> gget g 0 = Some r \<Longrightarrow>
    field_lookup t (snd a) i f \<Longrightarrow> sf_assignability_rel t (snd a) i k \<Longrightarrow>
    qualified_type_subtype t b (field_view s (fst a) f) \<Longrightarrow> slot_view s (fst a) k = Assignable \<Longrightarrow>
    stmt_typing t g s (SFldWrite x i y) g"
| st_create: "wf_senv t g \<Longrightarrow> gget g x = Some a \<Longrightarrow> lookup_list g xs = Some ts \<Longrightarrow>
    gget g 0 = Some r \<Longrightarrow> constructor_sig_lookup t c = Some k \<Longrightarrow> x \<noteq> 0 \<Longrightarrow>
    vpa_mutability_bound (bound_q_of b) (cqualifier k) = bound_q_of b \<Longrightarrow>
    list_all2 (qualified_type_subtype t) ts (map (adapt b) (cparams k)) \<Longrightarrow>
    qualified_type_subtype t (bound_q_of b,c) a \<Longrightarrow> stmt_typing t g s (SNew x b c xs) g"
| st_invoke: "wf_senv t g \<Longrightarrow> gget g x = Some a \<Longrightarrow> gget g y = Some b \<Longrightarrow> lookup_list g xs = Some ts \<Longrightarrow>
    gget g 0 = Some r \<Longrightarrow> find_method t (snd b) n d \<Longrightarrow> x \<noteq> 0 \<Longrightarrow> m = msignature d \<Longrightarrow>
    qualified_type_subtype t (call_view s b (mret m)) a \<Longrightarrow>
    qualified_type_subtype t b (call_view s b (mreceiver m)) \<or>
      (fst b = ROQ \<and> fst (mreceiver m) = RDMQ \<and> base_subtype t (snd b) (snd (mreceiver m))) \<Longrightarrow>
    list_all2 (\<lambda>v p. qualified_type_subtype t v (call_view s b p)) ts (mparams m) \<Longrightarrow>
    scope_sub (mscope m) s \<Longrightarrow> stmt_typing t g s (SCall x n y xs) g"
| st_seq: "wf_senv t g \<Longrightarrow> stmt_typing t g s a h \<Longrightarrow> stmt_typing t h s b k \<Longrightarrow> stmt_typing t g s (SSeq a b) k"

lemma stmt_typing_wf_env: "stmt_typing t g s a h \<Longrightarrow> wf_senv t g"
  by (cases rule: stmt_typing.cases) auto

definition wf_constructor_object where
  "wf_constructor_object t c k \<longleftrightarrow> parent_lookup t c = None \<and> constructor_def_lookup t c = Some k \<and>
    class_bound t c = Some (cqualifier k) \<and> cparams k = [] \<and> collect_fields t c []"
definition wf_constructor where
  "wf_constructor t c k \<longleftrightarrow> class_bound t c = Some (cqualifier k) \<and>
    list_all (\<lambda>a. wf_stypeuse t (fst a) (snd a)) (cparams k) \<and>
    (\<exists>fs. collect_fields t c fs \<and> length (cparams k) = length fs \<and>
      list_all2 (\<lambda>a f. qualified_type_subtype t (adapt (cqualifier k) a)
        (vpa_mutability_constructor_fld (cqualifier k) (mutability (ftype f)), f_base_type (ftype f)))
        (cparams k) fs)"

definition wf_method where
  "wf_method t c d \<longleftrightarrow> (let m = msignature d; b = mbody d in
    wf_stypeuse t (fst (mret m)) (snd (mret m)) \<and>
    (\<exists>g a. stmt_typing t (initial_env m) (mscope m) (mbody_stmt b) g \<and>
     mreturn b < length g \<and> gget g (mreturn b) = Some a \<and> qualified_type_subtype t a (mret m)) \<and>
    (\<forall>u p v q. find_class t c = Some u \<longrightarrow> parent_class (csig u) = Some p \<longrightarrow>
     class_bound t c = Some q \<longrightarrow> find_method t p (mname m) v \<longrightarrow> compatible t q m (msignature v)) \<and>
    snd (mreceiver m) = c \<and> (readonly_scope (mscope m) \<longrightarrow> no_mutable_roots m))"

lemma wf_method_receiver_class:
  "wf_method t c d \<Longrightarrow> snd (mreceiver (msignature d)) = c"
  by (simp add: wf_method_def Let_def)
lemma wf_method_readonly_roots:
  "wf_method t c d \<Longrightarrow> readonly_scope (mscope (msignature d)) \<Longrightarrow> no_mutable_roots (msignature d)"
  by (simp add: wf_method_def Let_def)

definition wf_class where
  "wf_class t d \<longleftrightarrow> (let c = cname (csig d); b = cbody d in
    distinct (map (mname \<circ> msignature) (cmethods b)) \<and>
    (case parent_class (csig d) of
      None \<Rightarrow> class_qualifier (csig d) = RDM_c \<and> cfields b = [] \<and> cmethods b = [] \<and>
        wf_constructor_object t c (ctor b) \<and> list_all (wf_field t) (cfields b)
    | Some p \<Rightarrow> p < c \<and> wf_constructor t c (ctor b) \<and> list_all (wf_method t c) (cmethods b) \<and>
        (case class_bound t p of None \<Rightarrow> collect_fields t c []
         | Some q \<Rightarrow> \<exists>fs. collect_fields t c fs \<and> (class_qualifier (csig d) = q \<or> q = RDM_c)
                    \<and> list_all (wf_field t) fs)))"
definition wf_class_table where
  "wf_class_table t \<longleftrightarrow> list_all (wf_class t) t \<and>
    (\<exists>d. find_class t 0 = Some d \<and> parent_class (csig d) = None) \<and>
    (\<forall>i d. 0 < i \<longrightarrow> find_class t i = Some d \<longrightarrow> parent_class (csig d) \<noteq> None) \<and>
    (\<forall>i d. find_class t i = Some d \<longrightarrow> cname (csig d) = i)"

lemma find_class_cname_consistent:
  "wf_class_table t \<Longrightarrow> find_class t i = Some d \<Longrightarrow> cname (csig d) = i"
  unfolding wf_class_table_def by blast
lemma class_at:
  "wf_class_table t \<Longrightarrow> find_class t i = Some d \<Longrightarrow> wf_class t d"
  unfolding wf_class_table_def by (elim conjE, erule (1) Forall_nth_error)
lemma parent_implies_strict_ordering:
  "wf_class_table t \<Longrightarrow> c < length t \<Longrightarrow> find_class t c = Some d \<Longrightarrow> parent_class (csig d) = Some p \<Longrightarrow> p < c"
  by (frule (1) find_class_cname_consistent, drule (1) class_at)
     (auto simp: wf_class_def Let_def)
lemma collect_fields_exists:
  assumes "wf_class_table t" "c < length t"
  shows "\<exists>fs. collect_fields t c fs"
proof -
  obtain d where d: "find_class t c = Some d" using find_class_Some assms by blast
  have w: "wf_class t d" using class_at assms d by blast
  have n: "cname (csig d) = c" using find_class_cname_consistent assms d by blast
  show ?thesis using w unfolding wf_class_def Let_def wf_constructor_object_def wf_constructor_def
    by (auto simp: n split: option.splits)
qed
lemma find_overriding_method_deterministic:
  "wf_class_table t \<Longrightarrow> c < length t \<Longrightarrow> find_method t c n a \<Longrightarrow> find_method t c n b \<Longrightarrow> a = b"
  by (rule find_method_with_name_deterministic) assumption+

end
