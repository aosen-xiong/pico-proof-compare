import Pico.ReadonlyNoMutation

namespace Pico
open q q_r value eval_result method_scope a
variable {ct : class_table} {h h' : heap} {s s' : s_env} {r r' : r_env} {mt : method_scope}
  {x f y : Var} {st : stmt} {i j : Loc} {c d : class_name} {vs ws us : List value}
  {qr : q_r} {t : qualified_type}

variable {m : method_name} {zs : List Var} {md : method_def}

theorem readonly_field_write_preservation_with_end {g} (eq : st = .SFldWrite x g y)
    (get : static_getType s x = some t) (ro : t.sqtype = RO) (w : wf_r_config ct s r h)
    (ty : stmt_typing ct s mt st s') (_ : readonly_state_method_scope mt)
    (ev : eval_stmt ct r h st OK r h') (val : runtime_getVal r x = some (Iot i))
    (obj : runtime_getObj h i = some ⟨⟨qr, c⟩, vs⟩)
    (last : runtime_getObj h' i = some ⟨⟨qr, c⟩, ws⟩)
    (prot : sf_assignability_rel ct c f Final ∨ sf_assignability_rel ct c f RDA) :
    vs[f]? = ws[f]? := by
  subst st
  cases ty with
  | write _ gx _ _ _ stat _ allow =>
    cases Option.some.inj (gx.symm.trans get)
    cases ev with
    | write vx he _ _ _ _ =>
      cases Option.some.inj (vx.symm.trans val)
      cases Option.some.inj (he.symm.trans obj)
      have base := runtime_value_base_subtype w get val (c := c) (by simp [r_basetype, obj])
      have ne : g ≠ f := by
        intro same
        subst g
        rw [ro] at allow
        rcases prot with p | p <;>
          cases sf_assignability_consistent_subtype w.1 base p stat <;> cases mt <;> contradiction
      simp only [update_field, obj] at last
      rw [runtime_getObj_update_same _ _ _ (runtime_getObj_dom obj)] at last
      cases Option.some.inj last
      exact (update_diff _ _ ne).symm

theorem readonly_field_write_preservation {g} (eq : st = .SFldWrite x g y)
    (get : static_getType s x = some t) (ro : t.sqtype = RO) (w : wf_r_config ct s r h)
    (ty : stmt_typing ct s mt st s') (safe : readonly_state_method_scope mt)
    (ev : eval_stmt ct r h st OK r' h') (val : runtime_getVal r x = some (Iot i))
    (obj : runtime_getObj h i = some ⟨⟨qr, c⟩, vs⟩)
    (prot : sf_assignability_rel ct c f Final ∨ sf_assignability_rel ct c f RDA) :
    ∃ ws, runtime_getObj h' i = some ⟨⟨qr, c⟩, ws⟩ ∧ vs[f]? = ws[f]? := by
  obtain ⟨_, last⟩ := runtime_preserves_r_type_heap obj ev
  subst st
  have same : r' = r := by cases ev; rfl
  subst r'
  exact ⟨_, last, readonly_field_write_preservation_with_end rfl get ro w ty safe ev val obj last prot⟩

theorem callee_frame_respects_protected_set {ms : method_sig}
    (w : wf_r_config ct (frame ms) ⟨Iot i :: vs⟩ h) (safe : signature_has_no_mutable_roots ms) :
    env_respects_protected_set (reachable_locations_from_initial_env h ⟨Iot i :: vs⟩)
      (frame ms) ⟨Iot i :: vs⟩ := by
  apply confinement_from_all_readonly_env w
  intro j t get
  cases j with
  | zero => cases Option.some.inj (show some ms.mreceiver = some t from get); exact safe.1
  | succ k => exact safe.2 t (List.mem_of_getElem? (i := k) get)

def reachable_locations_from_vals (h : heap) (vs : List value) (j : Loc) :=
  ∃ i, Iot i ∈ vs ∧ reachable h i j

theorem reachable_locations_subset_reachable_from_method_frame (h : heap) (i : Loc) (vs : List value) :
    ∀ j, reachable_locations_from_vals h (Iot i :: vs) j →
      reachable_locations_from_initial_env h ⟨Iot i :: vs⟩ j := by
  rintro j ⟨l, mem, reach⟩
  obtain ⟨_, e⟩ := List.getElem?_of_mem mem
  exact ⟨_, l, e, reach⟩

theorem successful_typed_safe_call_body (get : static_getType s y = some t)
    (lookup : FindMethodWithName ct t.sctype m md) (w : wf_r_config ct s r h)
    (ty : stmt_typing ct s mt (.SCall x m y zs) s')
    (ev : eval_stmt ct r h (.SCall x m y zs) OK r' h')
    (val : runtime_getVal r y = some (Iot i)) (args : runtime_lookup_list r zs = some vs)
    (safe : readonly_state_method_scope mt) :
    ∃ (dyn : method_def) (post : s_env) (out : r_env), method_signature_refinement ct dyn.msignature md.msignature ∧
      stmt_typing ct (frame dyn.msignature) dyn.msignature.mscope dyn.mbody.mbody_stmt post ∧
      wf_r_config ct (frame dyn.msignature) ⟨Iot i :: vs⟩ h ∧
      eval_stmt ct ⟨Iot i :: vs⟩ h dyn.mbody.mbody_stmt OK out h' ∧
      signature_has_no_mutable_roots dyn.msignature ∧ readonly_state_method_scope dyn.msignature.mscope ∧
      method_scope_subtype dyn.msignature.mscope mt := by
  cases ev with
  | call vy base dyn rt body _ =>
    cases Option.some.inj (vy.symm.trans val)
    cases Option.some.inj (rt.symm.trans args)
    obtain ⟨_, typed, cfg⟩ := typed_call_has_wf_callee_frame w ty val base dyn args
    have sub := dynamic_scope w ty val base dyn
    exact ⟨_, _, _, runtime_call_signature_refines w get val base dyn lookup, typed, cfg, body,
      typed_safe_call_runtime_no_mutable_roots w ty safe val base dyn,
      readonly_state_submethod safe sub, sub⟩
  | callFail => contradiction

theorem call_protected_slot (eq : st = .SCall x m y zs) (get : static_getType s y = some t)
    (lookup : FindMethodWithName ct t.sctype m md) (w : wf_r_config ct s r h)
    (ty : stmt_typing ct s mt st s') (safe : readonly_state_method_scope mt)
    (ev : eval_stmt ct r h st OK r' h') (val : runtime_getVal r y = some (Iot i))
    (args : runtime_lookup_list r zs = some us)
    (_reach : reachable_locations_from_vals h (Iot i :: us) j)
    (obj : runtime_getObj h j = some ⟨⟨qr, c⟩, vs⟩)
    (prot : protected_field_condition ct c f mt) :
    ∃ ws, runtime_getObj h' j = some ⟨⟨qr, c⟩, ws⟩ ∧ vs[f]? = ws[f]? := by
  subst st
  obtain ⟨_, _, _, _, typed, cfg, body, roots, sc, sub⟩ :=
    successful_typed_safe_call_body get lookup w ty ev val args safe
  exact protected_slot (callee_frame_respects_protected_set cfg roots) cfg typed sc body obj
    (protected_sub prot sub)

theorem readonly_state_preservation (eq : st = .SCall x m y zs) (get : static_getType s y = some t)
    (lookup : FindMethodWithName ct t.sctype m md) (w : wf_r_config ct s r h)
    (ty : stmt_typing ct s mt st s') (safe : readonly_state_method_scope mt)
    (ev : eval_stmt ct r h st OK r' h') (val : runtime_getVal r y = some (Iot i))
    (args : runtime_lookup_list r zs = some us)
    (reach : reachable_locations_from_vals h (Iot i :: us) j)
    (obj : runtime_getObj h j = some ⟨⟨qr, c⟩, vs⟩)
    (prot : sf_assignability_rel ct c f Final ∨ sf_assignability_rel ct c f RDA) :
    ∃ ws, runtime_getObj h' j = some ⟨⟨qr, c⟩, ws⟩ ∧ vs[f]? = ws[f]? :=
  call_protected_slot eq get lookup w ty safe ev val args reach obj (prot.imp_right Or.inl)

theorem readonly_state_preservation_with_end (eq : st = .SCall x m y zs) (get : static_getType s y = some t)
    (lookup : FindMethodWithName ct t.sctype m md) (w : wf_r_config ct s r h)
    (ty : stmt_typing ct s mt st s') (safe : readonly_state_method_scope mt)
    (ev : eval_stmt ct r h st OK r' h') (val : runtime_getVal r y = some (Iot i))
    (args : runtime_lookup_list r zs = some us)
    (reach : reachable_locations_from_vals h (Iot i :: us) j)
    (obj : runtime_getObj h j = some ⟨⟨qr, c⟩, vs⟩)
    (last : runtime_getObj h' j = some ⟨⟨qr, c⟩, ws⟩)
    (prot : sf_assignability_rel ct c f Final ∨ sf_assignability_rel ct c f RDA) :
    vs[f]? = ws[f]? := by
  obtain ⟨_, e, he⟩ := readonly_state_preservation eq get lookup w ty safe ev val args reach obj prot
  grind

end Pico
