import Pico.Bigstep

namespace Pico
open q q_r value eval_result method_scope
variable {ct : class_table} {c d : class_name} {m : method_name} {md : method_def}
  {h h' : heap} {r r' : r_env} {s s' : s_env} {st : stmt} {mt : method_scope}
  {i j k : Loc} {t u : qualified_type} {ctx : q_r} {vs : List value} {v : value}

theorem method_body_well_typed_by_find (w : wf_class_table ct) (hc : c < ct.length)
    (get : FindMethodWithName ct c m md) :
    ∃ out, stmt_typing ct (md.msignature.mreceiver :: md.msignature.mparams)
      md.msignature.mscope md.mbody.mbody_stmt out := by
  obtain ⟨_, _, _, _, _, wf⟩ := method_lookup_in_wellformed_inherited w hc get
  obtain ⟨_, _, _, body, _⟩ := wf
  exact ⟨_, body⟩

theorem wf_method_sig_types (wf : wf_method ct c md) :
    wf_stypeuse ct md.msignature.mreceiver.sqtype md.msignature.mreceiver.sctype ∧
    Forall (fun t => wf_stypeuse ct t.sqtype t.sctype) md.msignature.mparams := by
  obtain ⟨_, _, _, body, _⟩ := wf
  simpa [Forall] using (stmt_typing_wf_env body).2

theorem method_sig_wf_receiver_by_find (w : wf_class_table ct) (hc : c < ct.length)
    (get : FindMethodWithName ct c m md) :
    wf_stypeuse ct md.msignature.mreceiver.sqtype md.msignature.mreceiver.sctype := by
  obtain ⟨_, _, _, _, _, wf⟩ := method_lookup_in_wellformed_inherited w hc get
  exact (wf_method_sig_types wf).1

theorem method_sig_wf_parameters_by_find (w : wf_class_table ct) (hc : c < ct.length)
    (get : FindMethodWithName ct c m md) :
    Forall (fun t => wf_stypeuse ct t.sqtype t.sctype) md.msignature.mparams := by
  obtain ⟨_, _, _, _, _, wf⟩ := method_lookup_in_wellformed_inherited w hc get
  exact (wf_method_sig_types wf).2

theorem constructor_lookup_wf {cs} (w : wf_class_table ct) (_ : c < ct.length)
    (get : constructor_sig_lookup ct c = some cs) : wf_constructor ct c cs := by
  obtain ⟨ctor, e, rfl⟩ := constructor_sig_lookup_implies_def get
  obtain ⟨dc, hc, rfl⟩ := Option.map_eq_some_iff.mp e
  rw [← find_class_cname_consistent w hc]
  cases Forall_nth_error w.1 hc with
  | root _ _ _ _ wf =>
    obtain ⟨_, _, b, emp, cf⟩ := wf
    refine ⟨b.symm, ?_, [], cf, ?_, ?_⟩ <;> rw [emp]
    · simp [Forall]
    · rfl
    · exact .nil
  | child _ _ wf => exact wf

theorem constructor_params_field_count {ctor : constructor_def} {cs : constructor_sig} {fs}
    (w : wf_class_table ct) (hc : c < ct.length) (get : constructor_def_lookup ct c = some ctor)
    (eq : cs = ctor.csignature) (cf : CollectFields ct c fs) : cs.cparams.length = fs.length := by
  have e : constructor_sig_lookup ct c = some cs := by simp [constructor_sig_lookup, get, eq]
  obtain ⟨_, _, _, cf', len, _⟩ := constructor_lookup_wf w hc e
  rw [collect_fields_deterministic_rel cf cf']
  exact len

theorem heap_grows {res} (ev : eval_stmt ct r h st res r' h') : h.length ≤ h'.length := by
  induction ev with
  | seq _ _ ih jk => exact Nat.le_trans ih jk
  | write => simp [update_field_length]
  | _ => first | assumption | simp

theorem eval_stmt_preserves_heap_domain_simple (ev : eval_stmt ct r h st OK r' h') :
    h.length ≤ h'.length := heap_grows ev

theorem runtime_getObj_app_left {o} (extra : Obj) (dom : i < h.length)
    (get : runtime_getObj h i = some o) : runtime_getObj (h ++ [extra]) i = some o :=
  (heap_extension_preserves_objects extra dom).trans get

theorem eval_stmt_preserves_r_type {rt} (ev : eval_stmt ct r h st OK r' h')
    (e : r_type h i = some rt) (_ : i < h.length) : r_type h' i = some rt := by
  obtain ⟨⟨_, _⟩, get, rfl⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨_, e'⟩ := runtime_preserves_r_type_heap get ev
  simp [r_type, e']

theorem eval_stmt_preserves_r_muttype (ev : eval_stmt ct r h st OK r' h')
    (e : r_muttype h i = some ctx) (_ : i < h.length) : r_muttype h' i = some ctx := by
  obtain ⟨⟨_, _⟩, get, rfl⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨_, e'⟩ := runtime_preserves_r_type_heap get ev
  simp [r_muttype, e']

theorem r_basetype_in_dom (w : wf_heap ct h) (e : r_basetype h i = some c) : c < ct.length := by
  obtain ⟨o, get, rfl⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨_, e', ⟨_, _, dom, _⟩, _⟩ := w i (runtime_getObj_dom get)
  cases Option.some.inj (e'.symm.trans get)
  exact dom

theorem sq_vpa_tt_eq_qq_abstract_state (t u : qualified_type) :
    (vpa_mutability_tt_abstract_state t u).sqtype =
      vpa_mutability_qq_abstract_state t.sqtype u.sqtype := rfl

theorem sq_vpa_tt_eq_qq_readonly_state (t u : qualified_type) :
    (vpa_mutability_tt_readonly_state t u).sqtype =
      vpa_mutability_qq_readonly_state t.sqtype u.sqtype := rfl

theorem collect_fields_consistent_through_runtime_static {fs gs x y} (_ : wf_class_table ct)
    (sub : base_subtype ct c d) (cf : CollectFields ct c fs) (cg : CollectFields ct d gs)
    (e : gget fs i = some x) (f : gget gs i = some y) : x = y :=
  field_lookup_deterministic_rel (.found cf e) (field_inheritance_subtyping sub (.found cg f))

theorem sf_assignability_consistent_subtype {x y} (_ : wf_class_table ct) (sub : base_subtype ct c d)
    (a₁ : sf_assignability_rel ct c i x) (a₂ : sf_assignability_rel ct d i y) : x = y :=
  sf_assignability_deterministic_rel a₁ (sf_assignability_subtyping sub a₂)

theorem correspondence_to_typable (_ : get_this_var_mapping r.vars = some k)
    (_ : r_muttype h k = some ctx)
    (corr : ∀ i, i < s.length → ∀ t, static_getType s i = some t →
      ∃ v, runtime_getVal r i = some v ∧ valueTyped ct h ctx v t)
    (dom : i < s.length) (st : static_getType s i = some t) (rt : runtime_getVal r i = some (Iot j)) :
    wf_r_typable ct h j t ctx := by
  obtain ⟨_, eq, ok⟩ := corr i dom t st
  cases Option.some.inj (eq.symm.trans rt)
  exact ok

theorem Forall2_from_nth {A B : Type} {P : A → B → Prop} {xs : List A} {ys : List B}
    (len : xs.length = ys.length)
    (e : ∀ (i : Nat) x y, i < xs.length → xs[i]? = some x → ys[i]? = some y → P x y) :
    Forall2 P xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [Forall2.nil]
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      exact .cons (e 0 x y (Nat.zero_lt_succ _) rfl rfl)
        (ih (Nat.succ.inj len) fun i a b hi => e (i+1) a b (Nat.succ_lt_succ hi))

theorem get_this_var_mapping_update_nonzero (vs : List value) (v : value) (ne : i ≠ 0) :
    get_this_var_mapping (update i v vs) = get_this_var_mapping vs := by
  cases i with
  | zero => contradiction
  | succ => cases vs with
    | nil => rfl
    | cons x _ => cases x <;> rfl

theorem get_this_var_mapping_update_vars_nonzero (r : r_env) (v : value) (ne : i ≠ 0) :
    get_this_var_mapping (set_vars r (update i v r.vars)).vars = get_this_var_mapping r.vars :=
  get_this_var_mapping_update_nonzero _ _ ne

theorem receiver_eq (ty : stmt_typing ct s mt st s') (ev : eval_stmt ct r h st OK r' h') :
    get_this_var_mapping r.vars = get_this_var_mapping r'.vars := by
  induction ty generalizing r h r' h' with
  | decl => cases ev; exact (get_this_var_mapping_app_null_last _).symm
  | assign _ _ _ ne | new _ _ _ _ _ ne | call _ _ _ _ _ _ ne =>
    cases ev <;> first | contradiction | exact (get_this_var_mapping_update_nonzero _ _ ne).symm
  | seq _ _ _ ih jk =>
    cases ev with
    | seq fst snd => exact (ih fst).trans (jk snd)
    | seqFail => contradiction
  | _ => cases ev; rfl


theorem eval_stmt_preserves_receiver_addr_typed (ty : stmt_typing ct s mt st s')
    (ev : eval_stmt ct r h st OK r' h') (e : get_this_var_mapping r.vars = some i) :
    get_this_var_mapping r'.vars = some i := (receiver_eq ty ev).symm.trans e

theorem eval_stmt_preserves_receiver_addr_typed_backwards (_ : wf_r_config ct s r h)
    (ty : stmt_typing ct s mt st s') (ev : eval_stmt ct r h st OK r' h')
    (e : get_this_var_mapping r'.vars = some i) :
    get_this_var_mapping r.vars = some i := (receiver_eq ty ev).trans e

theorem eval_stmt_preserves_receiver_addr_mapping_eq (_ : wf_r_config ct s r h)
    (ty : stmt_typing ct s mt st s') (ev : eval_stmt ct r h st OK r' h') :
    get_this_var_mapping r.vars = get_this_var_mapping r'.vars := receiver_eq ty ev

theorem eval_stmt_preserves_receiver_addr_eq_loc' (_ : wf_r_config ct s r h)
    (ty : stmt_typing ct s mt st s') (ev : eval_stmt ct r h st OK r' h')
    (e : get_this_var_mapping r.vars = some i) (f : get_this_var_mapping r'.vars = some j) :
    i = j := Option.some.inj (e.symm.trans ((receiver_eq ty ev).trans f))

theorem receiver_mutability_exists_from_bound (hi : i < h.length) :
    ∃ u, r_muttype h i = some u := by
  obtain ⟨_, _, e⟩ := runtime_getObj_Some hi
  simp [r_muttype, e]

theorem eval_stmt_preserves_r_muttype_backwards (ev : eval_stmt ct r h st OK r' h')
    (e : r_muttype h' i = some ctx) (hi : i < h.length) : r_muttype h i = some ctx := by
  obtain ⟨_, he⟩ := receiver_mutability_exists_from_bound hi
  exact he.trans ((eval_stmt_preserves_r_muttype ev he hi).symm.trans e)

theorem get_this_exists_from_wf_r_config (w : wf_r_config ct s r h) :
    ∃ i, get_this_var_mapping r.vars = some i := by
  obtain ⟨_, he, _⟩ := w.2.2.1.2.1
  exact ⟨_, he⟩

theorem receiver_mutability_exists_wf_renv (w : wf_renv ct r h)
    (e : get_this_var_mapping r.vars = some i) : ∃ u, r_muttype h i = some u := by
  obtain ⟨_, eq, hi⟩ := w.2.1
  cases Option.some.inj (eq.symm.trans e)
  exact receiver_mutability_exists_from_bound hi

theorem r_muttype_update_field_preserve (h : heap) (i f : Nat) (v : value) (j : Nat) :
    r_muttype (update_field h i f v) j = r_muttype h j := by
  unfold update_field r_muttype
  split
  · rfl
  next o get =>
    by_cases e : i = j
    · subst j
      rw [runtime_getObj_update_same _ _ _ (runtime_getObj_dom get), get]
      rfl
    · rw [runtime_getObj_update_diff _ _ _ _ e]

theorem r_muttype_app_preserve_old (o : Obj) (d : i < h.length) :
    r_muttype (h ++ [o]) i = r_muttype h i := by
  unfold r_muttype
  rw [heap_extension_preserves_objects o d]

theorem r_muttype_app_preserve_old_Some {o} (d : i < h.length)
    (e : r_muttype (h ++ [o]) i = some ctx) : r_muttype h i = some ctx :=
  (r_muttype_app_preserve_old o d).symm.trans e

theorem preservation_skip (ty : stmt_typing ct s mt .SSkip s') (w : wf_r_config ct s r h) :
    wf_r_config ct s' r h := by cases ty; exact w

theorem preservation_local_ok (w : wf_r_config ct s r h)
    (ty : stmt_typing ct s mt (.SLocal t i) s') (ev : eval_stmt ct r h (.SLocal t i) OK r' h') :
    wf_r_config ct s' r' h' := by
  cases ev
  cases ty with
  | decl _ wt _ _ =>
    obtain ⟨wc, wh, ⟨hr, ⟨l, addr, dom⟩, valid⟩, ⟨hs, types⟩, len, corr⟩ := w
    refine ⟨wc, wh, ⟨by simp, ⟨l, (get_this_var_mapping_app_null_last _).trans addr, dom⟩,
      ?_⟩, ⟨by simp, ?_⟩, by simp [len], ?_⟩
    · simpa [Forall, or_imp, forall_and, validValue] using valid
    · simpa [Forall, or_imp, forall_and, wt] using types
    · intro a b ha hb j hj t' ht
      rw [List.length_append, List.length_singleton] at hj
      change get_this_var_mapping (r.vars ++ [Null_a]) = _ at ha
      rw [get_this_var_mapping_app_null_last] at ha
      by_cases old : j < s.length
      · change (s ++ [t])[j]? = _ at ht
        rw [List.getElem?_append_left old] at ht
        obtain ⟨v, get, ok⟩ := corr a b ha hb j old _ ht
        exact ⟨v, (List.getElem?_append_left (len ▸ old : j < r.vars.length)).trans get, ok⟩
      · have e : j = r.vars.length := by omega
        subst j
        exact ⟨Null_a, List.getElem?_concat_length, trivial⟩

theorem valueTyped.valid (ok : valueTyped ct h ctx v t) : validValue h v := by
  cases v with
  | Null_a => trivial
  | Iot l =>
    obtain ⟨rt, e, _⟩ := ok
    obtain ⟨_, get, _⟩ := Option.map_eq_some_iff.mp e
    simp [validValue, get]

theorem valueTyped.sub (ok : valueTyped ct h ctx v t) (wh : wf_heap ct h)
    (sub : qualified_type_subtype ct t u) : valueTyped ct h ctx v u := by
  cases v with
  | Null_a => trivial
  | Iot _ => exact wf_r_typable_subtype wh ok sub

theorem config_assign (w : wf_r_config ct s r h) (ne : j ≠ 0) (get : static_getType s j = some t)
    (addr : get_this_var_mapping r.vars = some i) (mu : r_muttype h i = some ctx)
    (ok : valueTyped ct h ctx v t) : wf_r_config ct s (update_r_env_value r j v) h := by
  obtain ⟨wc, wh, ⟨hr, recv, valid⟩, ws, len, corr⟩ := w
  have dom : j < r.vars.length := len ▸ static_getType_dom get
  have same : get_this_var_mapping (update_r_env_value r j v).vars = get_this_var_mapping r.vars :=
    get_this_var_mapping_update_nonzero _ _ ne
  refine ⟨wc, wh, ⟨by simpa [update_r_env_value] using hr, by rw [same]; exact recv,
    Forall_update valid ok.valid dom⟩, ws, by simpa [update_r_env_value] using len, ?_⟩
  intro l b ha hb k hk u hu
  rw [same] at ha
  cases Option.some.inj (addr.symm.trans ha)
  cases Option.some.inj (mu.symm.trans hb)
  by_cases eq : j = k
  · subst k
    cases Option.some.inj (get.symm.trans hu)
    exact ⟨v, runtime_getVal_update_same _ _ _ dom, ok⟩
  · rw [runtime_getVal_update_diff _ _ _ _ eq]
    exact corr _ _ addr mu k hk u hu

theorem preservation_varass_ok {e} (w : wf_r_config ct s r h)
    (ty : stmt_typing ct s mt (.SVarAss j e) s') (ev : eval_stmt ct r h (.SVarAss j e) OK r' h') :
    wf_r_config ct s' r' h' := by
  cases ty with
  | assign _ te _ ne get sub =>
    cases ev with
    | assign _ eval =>
      obtain ⟨_, addr⟩ := get_this_exists_from_wf_r_config w
      obtain ⟨_, mu⟩ := receiver_mutability_exists_wf_renv w.2.2.1 addr
      exact config_assign w ne get addr mu ((expr_eval_preservation addr mu w te eval).sub w.2.1 sub)


theorem mapM_nth {A B : Type} {f : A → Option B} {xs ys y} (e : mapM f xs = some ys)
    (get : ys[i]? = some y) : ∃ x, xs[i]? = some x ∧ f x = some y := by
  induction xs generalizing ys i with
  | nil => simp [mapM] at e; subst ys; simp at get
  | cons x xs ih =>
    obtain ⟨_, _, xeq, tail, rfl⟩ := mapM_cons_some e
    cases i with
    | zero => exact ⟨x, rfl, xeq.trans get⟩
    | succ i => exact ih tail get

theorem static_getType_list_nth_zs {zs ts} (e : static_getType_list s zs = some ts)
    (get : ts[i]? = some t) : ∃ j, zs[i]? = some j ∧ static_getType s j = some t :=
  mapM_nth e get

theorem static_getType_list_index_strong {zs ts} (e : static_getType_list s zs = some ts)
    (idx : zs[i]? = some j) (get : ts[i]? = some t) : static_getType s j = some t := by
  obtain ⟨_, he, ok⟩ := static_getType_list_nth_zs e get
  cases Option.some.inj (he.symm.trans idx)
  exact ok

theorem runtime_lookup_list_nth_zs {zs} (e : runtime_lookup_list r zs = some vs)
    (get : vs[i]? = some v) : ∃ j, zs[i]? = some j ∧ runtime_getVal r j = some v :=
  mapM_nth e get

theorem config_context (w : wf_r_config ct s r h) :
    ∃ i ctx, get_this_var_mapping r.vars = some i ∧ r_muttype h i = some ctx := by
  obtain ⟨_, addr⟩ := get_this_exists_from_wf_r_config w
  obtain ⟨_, mu⟩ := receiver_mutability_exists_wf_renv w.2.2.1 addr
  exact ⟨_, _, addr, mu⟩

theorem runtime_value_base_subtype (w : wf_r_config ct s r h) (get : static_getType s i = some t)
    (val : runtime_getVal r i = some (Iot j)) (base : r_basetype h j = some c) :
    base_subtype ct c t.sctype := by
  obtain ⟨_, _, addr, mu⟩ := config_context w
  obtain ⟨rt, eq, sub, _⟩ := config_get addr mu w get val
  obtain ⟨_, obj, rfl⟩ := Option.map_eq_some_iff.mp eq
  simp [r_basetype, obj] at base
  exact base ▸ sub

variable {qr qt : q_r} {b : q_c} {x y : method_sig} {md' : method_def}

theorem runtime_call_signature_refines (w : wf_r_config ct s r h) (get : static_getType s i = some t)
    (val : runtime_getVal r i = some (Iot j)) (base : r_basetype h j = some c)
    (dyn : FindMethodWithName ct c m md) (stat : FindMethodWithName ct t.sctype m md') :
    method_signature_refinement ct md.msignature md'.msignature :=
  method_signature_refines_subtype w.1 (runtime_value_base_subtype w get val base) dyn stat

theorem runtime_call_scope_eq (w : wf_r_config ct s r h) (get : static_getType s i = some t)
    (val : runtime_getVal r i = some (Iot j)) (base : r_basetype h j = some c)
    (dyn : FindMethodWithName ct c m md) (stat : FindMethodWithName ct t.sctype m md') :
    md.msignature.mscope = md'.msignature.mscope :=
  method_signature_refinement_scope_eq (runtime_call_signature_refines w get val base dyn stat)

theorem super_type (w : wf_class_table ct) (sub : base_subtype ct c d)
    (ok : wf_rtypeuse ct qr c) : wf_rtypeuse ct qr d := by
  induction sub with
  | refl => exact ok
  | trans _ _ ih jk => exact jk (ih ok)
  | @parent c d hc hd hp =>
    obtain ⟨dc, e⟩ := find_class_Some hc
    obtain ⟨dd, f⟩ := find_class_Some hd
    obtain ⟨b, eq, _, agree⟩ := ok
    simp [parent_lookup, e] at hp
    simp [bound, e] at eq
    subst b
    have bd : bound ct d = some dd.signature.class_qualifier := by simp [bound, f]
    refine ⟨_, bd, hd, ?_⟩
    cases Forall_nth_error w.1 e with
    | root => grind
    | child sup _ _ _ _ fields =>
      cases Option.some.inj (sup.symm.trans hp)
      rw [bd] at fields
      obtain ⟨_, _, eq | eq, _⟩ := fields
      · rw [← eq]; exact agree
      · rw [eq]; cases qr <;> rfl

theorem runtime_qualifier_agrees_with_super_bound (w : wf_class_table ct)
    (sub : base_subtype ct c d) (ok : wf_rtypeuse ct qr c) (e : bound ct d = some b) :
    vpa_mutability_runtime_bound_agree qr b = true := by
  obtain ⟨_, eq, _, agree⟩ := super_type w sub ok
  cases Option.some.inj (eq.symm.trans e)
  exact agree

variable {p z l : q}

theorem qual_mono (ok : qualifier_typable_context qr p ctx) (sub : p ⊑ₚ z) :
    qualifier_typable_context qr z ctx := by
  cases sub with
  | refl => exact ok
  | rd => cases qr <;> exact .inl trivial
  | bot => cases qr <;> simp [qualifier_typable_context, qualifier_typable_heap,
      vpa_mutability_runtime] at ok

theorem override_ctx (agree : vpa_mutability_runtime_bound_agree ctx b = true) (p : q) :
    qualifier_typable_context qr (adaptQ b p) ctx ↔ qualifier_typable_context qr p ctx := by
  cases ctx <;> cases b <;> cases p <;> first | rfl | contradiction

theorem override_parameter_qualifier_typable (agree : vpa_mutability_runtime_bound_agree ctx b = true)
    (ok : qualifier_typable_context qr p ctx) (sub : adaptQ b p ⊑ₚ z) :
    qualifier_typable_context qr z ctx := qual_mono ((override_ctx agree p).mpr ok) sub

theorem wf_r_typable_override_parameter (agree : vpa_mutability_runtime_bound_agree ctx b = true)
    (ok : wf_r_typable ct h i t ctx) (sub : qualified_type_subtype ct (vpa_mutability_override b t) u) :
    wf_r_typable ct h i u ctx := by
  obtain ⟨rt, e, base, qual⟩ := ok
  exact ⟨rt, e, .trans base (qualified_type_subtype_base_subtype (x := vpa_mutability_override b t) sub),
    override_parameter_qualifier_typable agree qual (qualified_type_subtype_q_subtype sub)⟩

theorem override_return_qualifier_typable (agree : vpa_mutability_runtime_bound_agree ctx b = true)
    (ok : qualifier_typable_context qr z ctx) (sub : z ⊑ₚ adaptQ b p) :
    qualifier_typable_context qr p ctx := (override_ctx agree p).mp (qual_mono ok sub)

theorem wf_r_typable_override_return (agree : vpa_mutability_runtime_bound_agree ctx b = true)
    (ok : wf_r_typable ct h i t ctx) (sub : qualified_type_subtype ct t (vpa_mutability_override b u)) :
    wf_r_typable ct h i u ctx := by
  obtain ⟨rt, e, base, qual⟩ := ok
  exact ⟨rt, e, .trans base (qualified_type_subtype_base_subtype (y := vpa_mutability_override b u) sub),
    override_return_qualifier_typable agree qual (qualified_type_subtype_q_subtype sub)⟩

theorem call_return_qualifier_typable_abstract (recv : qualifier_typable_context qt p ctx)
    (res : qualifier_typable_context qr z qt) (sub : vpa_mutability_qq_abstract_state p z ⊑ₚ l) :
    qualifier_typable_context qr l ctx := by
  apply qual_mono _ sub
  cases z <;> cases qr <;> cases qt <;>
    simp [qualifier_typable_context, qualifier_typable_heap, vpa_mutability_runtime] at res
  all_goals cases p <;> cases ctx <;> first | exact .inl trivial | exact .inr rfl |
    simp [qualifier_typable_context, qualifier_typable_heap, vpa_mutability_runtime] at recv

theorem call_return_qualifier_typable_readonly (recv : qualifier_typable_context qt p ctx)
    (res : qualifier_typable_context qr z qt) (sub : vpa_mutability_qq_readonly_state p z ⊑ₚ l) :
    qualifier_typable_context qr l ctx := by
  cases z with
  | Mut =>
    apply qual_mono _ sub
    cases qr <;> cases p <;> first | exact .inl trivial | exact .inr rfl |
      simp [qualifier_typable_context, qualifier_typable_heap, vpa_mutability_runtime] at res
  | _ => exact call_return_qualifier_typable_abstract recv res sub


theorem runtime_info (wh : wf_heap ct h) (base : r_basetype h i = some c)
    (mu : r_muttype h i = some ctx) : wf_rtypeuse ct ctx c := by
  obtain ⟨o, obj, rfl⟩ := Option.map_eq_some_iff.mp base
  obtain ⟨_, e, ok, _⟩ := wh i (runtime_getObj_dom obj)
  cases Option.some.inj (e.symm.trans obj)
  simp [r_muttype, obj] at mu
  exact mu ▸ ok

theorem runtime_qual (mu : r_muttype h i = some qt) (ok : wf_r_typable ct h i t ctx) :
    qualifier_typable_context qt t.sqtype ctx := by
  obtain ⟨_, e, _, qual⟩ := ok
  obtain ⟨o, get, rfl⟩ := Option.map_eq_some_iff.mp e
  simp [r_muttype, get] at mu
  exact mu ▸ qual

theorem refinement_preserves_return_typability (ref : method_signature_refinement ct x y)
    (agree : ∀ d b, base_subtype ct c d → bound ct d = some b →
      vpa_mutability_runtime_bound_agree ctx b = true)
    (base : base_subtype ct c x.mreceiver.sctype) (ok : wf_r_typable ct h i x.mret ctx) :
    wf_r_typable ct h i y.mret ctx := by
  induction ref with
  | refl => exact ok
  | step b _ _ compat => exact wf_r_typable_override_return (agree _ _ base b) ok compat.2.2.1
  | trans left _ ih jk =>
    have sub := method_signature_refinement_receiver_base left (base_subtype_domain base).2
    exact jk (.trans base sub) (ih base ok)

theorem wf_r_typable_call_return_abstract {result : qualified_type} (mu : r_muttype h i = some qt)
    (recv : wf_r_typable ct h i t ctx) (ok : wf_r_typable ct h j u qt)
    (sub : qualified_type_subtype ct (vpa_mutability_tt_abstract_state t u) result) :
    wf_r_typable ct h j result ctx := by
  obtain ⟨rt, e, bs, qual⟩ := ok
  have base := qualified_type_subtype_base_subtype sub
  have qs := qualified_type_subtype_q_subtype sub
  exact ⟨rt, e, .trans bs base, call_return_qualifier_typable_abstract (runtime_qual mu recv) qual qs⟩

theorem refinement_preserves_call_result_abstract (wc : wf_class_table ct) (wh : wf_heap ct h)
    (base : r_basetype h i = some c) (mu : r_muttype h i = some qt)
    (recv : wf_r_typable ct h i t ctx) (ref : method_signature_refinement ct x y)
    (bs : base_subtype ct c x.mreceiver.sctype) (ok : wf_r_typable ct h j x.mret qt)
    (sub : qualified_type_subtype ct (vpa_mutability_tt_abstract_state t y.mret) u) :
    wf_r_typable ct h j u ctx := by
  have info := runtime_info wh base mu
  have ret := refinement_preserves_return_typability ref
    (fun _ _ s => runtime_qualifier_agrees_with_super_bound wc s info) bs ok
  exact wf_r_typable_call_return_abstract mu recv ret sub

theorem wf_r_typable_call_return_readonly {result : qualified_type} (mu : r_muttype h i = some qt)
    (recv : wf_r_typable ct h i t ctx) (ok : wf_r_typable ct h j u qt)
    (sub : qualified_type_subtype ct (vpa_mutability_tt_readonly_state t u) result) :
    wf_r_typable ct h j result ctx := by
  obtain ⟨rt, e, bs, qual⟩ := ok
  have base := qualified_type_subtype_base_subtype sub
  have qs := qualified_type_subtype_q_subtype sub
  exact ⟨rt, e, .trans bs base, call_return_qualifier_typable_readonly (runtime_qual mu recv) qual qs⟩

theorem refinement_preserves_call_result_readonly (wc : wf_class_table ct) (wh : wf_heap ct h)
    (base : r_basetype h i = some c) (mu : r_muttype h i = some qt)
    (recv : wf_r_typable ct h i t ctx) (ref : method_signature_refinement ct x y)
    (bs : base_subtype ct c x.mreceiver.sctype) (ok : wf_r_typable ct h j x.mret qt)
    (sub : qualified_type_subtype ct (vpa_mutability_tt_readonly_state t y.mret) u) :
    wf_r_typable ct h j u ctx := by
  have info := runtime_info wh base mu
  have ret := refinement_preserves_return_typability ref
    (fun _ _ s => runtime_qualifier_agrees_with_super_bound wc s info) bs ok
  exact wf_r_typable_call_return_readonly mu recv ret sub

abbrev frame (ms : method_sig) := ms.mreceiver :: ms.mparams

theorem config_values (w : wf_r_config ct s r h) (addr : get_this_var_mapping r.vars = some i)
    (mu : r_muttype h i = some ctx) : Forall2 (valueTyped ct h ctx) r.vars s :=
  Forall2_from_nth w.2.2.2.2.1.symm fun _ _ _ _ rt st => config_get addr mu w st rt

theorem config_of_values (wc : wf_class_table ct) (wh : wf_heap ct h) (ws : wf_senv ct s)
    (addr : get_this_var_mapping r.vars = some i) (mu : r_muttype h i = some ctx)
    (vals : Forall2 (valueTyped ct h ctx) r.vars s) : wf_r_config ct s r h := by
  obtain ⟨_, get, _⟩ := Option.map_eq_some_iff.mp mu
  refine ⟨wc, wh, ⟨vals.length_eq.symm ▸ ws.1, ⟨i, addr, runtime_getObj_dom get⟩, ?_⟩,
    ws, vals.length_eq.symm, ?_⟩
  · intro v mem
    obtain ⟨j, he⟩ := List.getElem?_of_mem mem
    have d := gget_dom he
    rw [vals.length_eq] at d
    obtain ⟨_, st⟩ := gget_Some d
    exact (Forall2_nth_error vals he st).valid
  · intro l b ha hb j dom t st
    cases Option.some.inj (addr.symm.trans ha)
    cases Option.some.inj (mu.symm.trans hb)
    rw [← vals.length_eq] at dom
    obtain ⟨_, rt⟩ := gget_Some dom
    exact ⟨_, rt, Forall2_nth_error vals rt st⟩

theorem Forall2.compose {A B C : Type} {P : A → B → Prop} {Q : B → C → Prop}
    {R : A → C → Prop} {xs ys zs} (h₁ : Forall2 P xs ys) (h₂ : Forall2 Q ys zs)
    (step : ∀ {x y z}, P x y → Q y z → R x z) : Forall2 R xs zs := by
  induction h₁ generalizing zs with
  | nil => cases h₂; exact .nil
  | cons h _ ih =>
    cases h₂ with
    | cons k l => exact .cons (step h k) (ih l)

theorem override_preserves_callee_frame (w : wf_r_config ct (frame y) ⟨Iot i :: vs⟩ h)
    (base : r_basetype h i = some c) (bs : base_subtype ct c x.mreceiver.sctype)
    (bd : bound ct x.mreceiver.sctype = some b) (_ : base_subtype ct x.mreceiver.sctype y.mreceiver.sctype)
    (ws : wf_senv ct (frame x)) (ok : method_override_compatible ct b x y) :
    wf_r_config ct (frame x) ⟨Iot i :: vs⟩ h := by
  obtain ⟨ctx, mu⟩ := receiver_mutability_exists_wf_renv w.2.2.1 (i := i) rfl
  have agree := runtime_qualifier_agrees_with_super_bound w.1 bs (runtime_info w.2.1 base mu) bd
  apply config_of_values w.1 w.2.1 ws (i := i) rfl mu
  cases config_values w rfl mu with
  | cons recv args =>
    refine .cons ?_ (args.compose ok.2.2.2.1 ?_)
    · obtain ⟨rt, e, _, qual⟩ := recv
      obtain ⟨o, get, rfl⟩ := Option.map_eq_some_iff.mp e
      simp [r_basetype, get] at base
      subst c
      exact ⟨_, e, bs, override_parameter_qualifier_typable agree qual ok.2.2.2.2⟩
    · intro v t u vt sub
      cases v with
      | Null_a => trivial
      | Iot _ => exact wf_r_typable_override_parameter agree vt sub

theorem refinement_preserves_callee_frame (ref : method_signature_refinement ct x y)
    (w : wf_r_config ct (frame y) ⟨Iot i :: vs⟩ h) (base : r_basetype h i = some c)
    (bs : base_subtype ct c x.mreceiver.sctype) : wf_r_config ct (frame x) ⟨Iot i :: vs⟩ h := by
  induction ref with
  | refl => exact w
  | step bd sub ws ok => exact override_preserves_callee_frame w base bs bd sub ws ok
  | trans left _ ih jk =>
    have sub := method_signature_refinement_receiver_base left (base_subtype_domain bs).2
    exact ih (jk w (.trans bs sub)) bs


def preservesTypes (h h' : heap) :=
  ∀ ⦃i rt⦄, r_type h i = some rt → r_type h' i = some rt

theorem valueTyped.lift (ext : preservesTypes h h') (ok : valueTyped ct h ctx v t) :
    valueTyped ct h' ctx v t := by
  cases v with
  | Null_a => trivial
  | Iot _ =>
    obtain ⟨_, e, rest⟩ := ok
    exact ⟨_, ext e, rest⟩

theorem config_lift (w : wf_r_config ct s r h) (wh : wf_heap ct h') (ext : preservesTypes h h') :
    wf_r_config ct s r h' := by
  obtain ⟨_, _, addr, mu⟩ := config_context w
  obtain ⟨o, e, rfl⟩ := Option.map_eq_some_iff.mp mu
  have he := ext (show r_type h _ = some o.rt_type by unfold r_type; rw [e]; rfl)
  obtain ⟨_, eq, rt⟩ := Option.map_eq_some_iff.mp he
  have good := config_values w addr mu
  refine config_of_values w.1 wh w.2.2.2.1 addr (ctx := o.rt_type.rqtype)
    (by simp [r_muttype, eq, rt]) ?_
  apply Forall2_from_nth good.length_eq
  intro j a b _ get st
  exact valueTyped.lift ext (Forall2_nth_error good get st)

theorem fields_lift {fs} (ext : preservesTypes h h')
    (ok : Forall2 (fieldTyped ct h qr) vs fs) : Forall2 (fieldTyped ct h' qr) vs fs := by
  apply Forall2_from_nth ok.length_eq
  intro j v fd _ get st
  have typed := Forall2_nth_error ok get st
  cases v with
  | Null_a => trivial
  | Iot _ =>
    obtain ⟨_, e, rest⟩ := typed
    exact ⟨_, ext e, rest⟩

theorem obj_lift {o} (ext : preservesTypes h h') (wf : wf_obj ct h i)
    (get : runtime_getObj h i = some o) (same : runtime_getObj h' i = some o) :
    wf_obj ct h' i := by
  obtain ⟨_, e, typ, _, cf, len, vals⟩ := wf
  cases Option.some.inj (e.symm.trans get)
  exact ⟨_, same, typ, _, cf, len, fields_lift ext vals⟩

theorem write_ext (h : heap) (i f : Nat) (v : value) : preservesTypes h (update_field h i f v) := by
  intro j rt get
  unfold update_field
  split
  · exact get
  next o e =>
    unfold r_type at *
    by_cases eq : i = j
    · subst j
      rw [runtime_getObj_update_same _ _ _ (runtime_getObj_dom e)]
      rw [e] at get
      exact get
    · rw [runtime_getObj_update_diff _ _ _ _ eq]
      exact get

theorem write_qualifier {fd : field_def} (mt : method_scope)
    (recv : qualifier_typable_context qt p ctx) (val : qualifier_typable_context qr z ctx)
    (sub : z ⊑ₚ (fieldView mt p fd).sqtype) :
    qualifier_typable_heap qr (vpa_mutability_rec_fld qt fd.ftype.mutability) := by
  have nz : z ≠ Bot := by
    intro e
    subst z
    cases qr <;> simp [qualifier_typable_context, qualifier_typable_heap, vpa_mutability_runtime] at val
  have ok := qual_mono val sub
  have nl : (fieldView mt p fd).sqtype ≠ Lost := by
    generalize (fieldView mt p fd).sqtype = u at *
    cases sub <;> grind
  clear sub val nz
  unfold fieldView at *
  generalize fd.ftype.mutability = f at *
  cases qt <;> cases ctx <;> cases p <;>
    simp [qualifier_typable_context, qualifier_typable_heap, vpa_mutability_runtime] at recv
  all_goals cases f <;> cases qr <;> first | trivial | skip
  all_goals cases mt <;> first | exact nl rfl | cases ok with
    | inl bad => exact False.elim bad
    | inr bad => contradiction

theorem heap_write {o fd f old} (wh : wf_heap ct h) (obj : runtime_getObj h i = some o)
    (_get : getVal o.fields_map f = some old) (lookup : FieldLookup ct o.rt_type.rctype f fd)
    (ok : fieldTyped ct h o.rt_type.rqtype v fd) : wf_heap ct (update_field h i f v) := by
  intro l dom
  rw [update_field_length] at dom
  have ext := write_ext h i f v
  by_cases eq : i = l
  · subst l
    obtain ⟨_, e, typ, fs, cf, len, vals⟩ := wh i dom
    cases Option.some.inj (e.symm.trans obj)
    obtain ⟨cf', found⟩ := lookup
    cases collect_fields_deterministic_rel cf cf'
    have updated := Forall2_update (x := v) vals (gget_dom found) (by
      intro fd' he
      cases Option.some.inj (found.symm.trans he)
      exact ok)
    refine ⟨set_fields_map o (update f v o.fields_map), ?_, typ, fs, cf,
      (update_length _ _ _).trans len, fields_lift ext updated⟩
    simp only [update_field, obj]
    exact runtime_getObj_update_same _ _ _ dom
  · obtain ⟨_, getOld⟩ := gget_Some dom
    apply obj_lift ext (wh l dom) getOld
    simp only [update_field, obj]
    exact (runtime_getObj_update_diff _ _ _ _ eq).trans getOld

theorem preservation_fldwrite_ok {f} (w : wf_r_config ct s r h)
    (ty : stmt_typing ct s mt (.SFldWrite i f j) s')
    (ev : eval_stmt ct r h (.SFldWrite i f j) OK r h') : wf_r_config ct s' r h' := by
  cases ty with
  | @write _ _ _ _ _ tx ty _ fd _ _ gx gy _ lookup _ sub _ =>
    cases ev with
    | @write _ _ _ _ _ loc o _ _ v vx obj get _ vy _ =>
      obtain ⟨_, ctx, addr, mu⟩ := config_context w
      obtain ⟨_, e, base, recv⟩ := config_get addr mu w gx vx
      simp [r_type, obj] at e
      subst_vars
      apply config_lift w _ (write_ext _ _ _ _)
      apply heap_write w.2.1 obj get (field_inheritance_subtyping base lookup)
      have ok := config_get addr mu w gy vy
      cases v with
      | Null_a => trivial
      | Iot l =>
        obtain ⟨_, eq, bs, val⟩ := ok
        have bs' := qualified_type_subtype_base_subtype sub
        exact ⟨_, eq, .trans bs bs', write_qualifier (fd := fd) mt recv val
          (qualified_type_subtype_q_subtype sub)⟩

theorem preservation_fldwrite_ok_abstract_state {f} (w : wf_r_config ct s r h)
    (ty : stmt_typing ct s AbstractState (.SFldWrite i f j) s')
    (ev : eval_stmt ct r h (.SFldWrite i f j) OK r h') : wf_r_config ct s' r h' :=
  preservation_fldwrite_ok w ty ev

theorem preservation_fldwrite_ok_readonly_state {f} (w : wf_r_config ct s r h)
    (ty : stmt_typing ct s ReadonlyState (.SFldWrite i f j) s')
    (ev : eval_stmt ct r h (.SFldWrite i f j) OK r h') : wf_r_config ct s' r h' :=
  preservation_fldwrite_ok w ty ev


theorem append_ext (h : heap) (o : Obj) : preservesTypes h (h ++ [o]) := by
  intro j rt get
  obtain ⟨_, e, rfl⟩ := Option.map_eq_some_iff.mp get
  simp [r_type, runtime_getObj_app_left o (runtime_getObj_dom e) e]

theorem append_heap {rt : runtime_type} (wh : wf_heap ct h) (info : wf_rtypeuse ct rt.rqtype rt.rctype)
    {fs} (cf : CollectFields ct rt.rctype fs) (typed : Forall2 (fieldTyped ct h rt.rqtype) vs fs) :
    wf_heap ct (h ++ [⟨rt, vs⟩]) := by
  intro l dom
  simp only [List.length_append, List.length_singleton] at dom
  by_cases old : l < h.length
  · obtain ⟨_, get⟩ := gget_Some old
    exact obj_lift (append_ext _ _) (wh l old) get (runtime_getObj_app_left _ old get)
  · have eq : l = h.length := by omega
    subst l
    exact ⟨_, runtime_getObj_last _ _ _, info, _, cf, typed.length_eq,
      fields_lift (append_ext _ _) typed⟩

theorem new_ctx {b' : q_c} (eq : vpa_mutability_bound (qc2q b) b' = qc2q b)
    (ok : qualifier_typable_context qr (adaptQ b p) ctx) :
    qualifier_typable_context qr (adaptQ b' p) (vpa_mutability_object_creation ctx b) := by
  cases b <;> cases b' <;> cases p <;> cases ctx <;> first | exact ok | contradiction

theorem constructor_values {b' : q_c} {ts ps} (wh : wf_heap ct h)
    (eq : vpa_mutability_bound (qc2q b) b' = qc2q b)
    (vals : Forall2 (valueTyped ct h ctx) vs ts)
    (sub : Forall2 (qualified_type_subtype ct) ts (List.map (vpa_mutability_constructor_param b) ps)) :
    Forall2 (valueTyped ct h (vpa_mutability_object_creation ctx b)) vs
      (ps.map (vpa_mutability_constructor_param b')) := by
  induction vals generalizing ps with
  | nil => cases ps <;> cases sub; exact .nil
  | @cons v t _ _ head _ ih =>
    cases ps with
    | nil => cases sub
    | cons a₁ tail =>
      cases sub with
      | cons first rest =>
        refine .cons ?_ (ih rest)
        have ok := head.sub wh first
        cases v with
        | Null_a => trivial
        | Iot _ =>
          obtain ⟨_, get, base, qual⟩ := ok
          exact ⟨_, get, base, new_ctx (p := a₁.sqtype) eq qual⟩

theorem init_fields {ps fs} (wh : wf_heap ct h)
    (vals : Forall2 (valueTyped ct h ctx) vs (List.map (vpa_mutability_constructor_param b) ps))
    (sub : Forall2 (fun t (fd : field_def) => qualified_type_subtype ct
      (vpa_mutability_constructor_param b t)
      ⟨vpa_mutability_constructor_fld b fd.ftype.mutability, fd.ftype.f_base_type⟩) ps fs)
    (agree : vpa_mutability_runtime_bound_agree ctx b = true) :
    Forall2 (fieldTyped ct h ctx) vs fs := by
  induction sub generalizing vs with
  | nil => cases vals; exact .nil
  | @cons t fd _ _ first _ ih =>
    cases vals with
    | @cons v _ _ _ head rest =>
      refine .cons ?_ (ih rest)
      have ok := head.sub wh first
      cases v with
      | Null_a => trivial
      | Iot _ =>
        obtain ⟨rt, get, base, qual⟩ := ok
        refine ⟨rt, get, base, ?_⟩
        change qualifier_typable_context _ (vpa_mutability_constructor_fld b fd.ftype.mutability) ctx at qual
        generalize fd.ftype.mutability = f at *
        generalize rt.rqtype = qv at *
        cases b <;> cases ctx <;> cases f <;> cases qv <;> first | trivial | contradiction |
          simp [qualifier_typable_context, qualifier_typable_heap, vpa_mutability_runtime,
            vpa_mutability_constructor_fld, vpa_mutability_stype_fld_abstract_state,
            vpa_mutability_qq_abstract_state, qf2q, qc2q] at qual

theorem preservation_new_ok {ys} (w : wf_r_config ct s r h)
    (ty : stmt_typing ct s mt (.SNew j b c ys) s') (ev : eval_stmt ct r h (.SNew j b c ys) OK r' h') :
    wf_r_config ct s' r' h' := by
  cases ty with
  | @new _ _ _ tx _ _ _ _ _ cs _ get args _ sigEq ne eq sub result =>
    cases ev with
    | @new _ _ _ _ _ _ l u vals this rt mu =>
      obtain ⟨_, addr⟩ := get_this_exists_from_wf_r_config w
      have e := Option.some.inj ((get_this_var_mapping_runtime_getVal addr).symm.trans this)
      cases e
      have dom := constructor_sig_lookup_dom sigEq
      obtain ⟨bd, _, fs, cf, _, params⟩ := constructor_lookup_wf w.1 dom sigEq
      have values := runtime_lookup_list_preserves_typing addr mu w args rt
      have agree : vpa_mutability_runtime_bound_agree (vpa_mutability_object_creation u b)
          cs.cqualifier = true := by
        generalize cs.cqualifier = b' at *
        cases b <;> cases b' <;> cases u <;> first | rfl | contradiction
      have fields := init_fields w.2.1 (constructor_values w.2.1 eq values sub) params agree
      let typ : runtime_type := ⟨vpa_mutability_object_creation u b, c⟩
      have wh := append_heap (rt := typ) w.2.1 ⟨_, bd, dom, agree⟩ cf fields
      have w' := config_lift w wh (append_ext _ _)
      obtain ⟨_, obj, _⟩ := Option.map_eq_some_iff.mp mu
      have mu' := (r_muttype_app_preserve_old (Obj.mk typ vals) (runtime_getObj_dom obj)).trans mu
      apply config_assign w' ne get addr mu'
      apply valueTyped.sub _ wh result
      refine ⟨typ, ?_, .refl dom, ?_⟩
      · unfold r_type
        rw [runtime_getObj_last]
        rfl
      · unfold typ
        cases b <;> cases u <;> exact .inl trivial

end Pico
