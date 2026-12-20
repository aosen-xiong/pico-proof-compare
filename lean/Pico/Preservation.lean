import Pico.Properties

namespace Pico
open q q_r value eval_result method_scope
variable {ct : class_table} {c : class_name} {m : method_name} {md : method_def}
  {h h' : heap} {r r' : r_env} {s s' : s_env} {st : stmt} {mt : method_scope}
  {i j k : Loc} {t u : qualified_type} {ctx qt qr : q_r} {vs : List value}
  {zs : List Var} {ts : List qualified_type}

def adaptCallQ (mt : method_scope) :=
  match mt with
  | AbstractState | ConcreteState => vpa_mutability_qq_abstract_state
  | ReadonlyState | TransitiveState => vpa_mutability_qq_readonly_state

theorem call_arg_qual {p v z : q} (recv : qualifier_typable_context qt p ctx)
    (val : qualifier_typable_context qr v ctx) (sub : v ⊑ₚ adaptCallQ mt p z) :
    qualifier_typable_context qr z qt := by
  have nz : v ≠ Bot := by
    intro e
    subst v
    cases qr <;> simp [qualifier_typable_context, qualifier_typable_heap, vpa_mutability_runtime] at val
  have ok := qual_mono val sub
  have nl : adaptCallQ mt p z ≠ Lost := by
    generalize adaptCallQ mt p z = y at *
    cases sub <;> grind
  clear val nz sub
  cases z <;> cases qr <;> cases qt <;> first | exact .inl trivial | exact .inr rfl | skip
  all_goals cases ctx <;> cases p <;>
    simp [qualifier_typable_context, qualifier_typable_heap, vpa_mutability_runtime] at recv
  all_goals cases mt <;> first | exfalso; exact nl rfl | cases ok with
    | inl bad => exact False.elim bad
    | inr bad => contradiction

theorem call_arg {a : qualified_type} (recv : qualifier_typable_context qt t.sqtype ctx)
    (val : wf_r_typable ct h i a ctx) (sub : qualified_type_subtype ct a (callView mt t u)) :
    wf_r_typable ct h i u qt := by
  obtain ⟨rt, e, base, qual⟩ := val
  have qs := qualified_type_subtype_q_subtype sub
  have bs := qualified_type_subtype_base_subtype sub
  refine ⟨_, e, .trans base ?_, call_arg_qual (mt := mt) recv qual ?_⟩
  · cases mt <;> exact bs
  · cases mt <;> exact qs

def receiverCompatible (ct : class_table) (mt : method_scope) (t u : qualified_type) :=
  qualified_type_subtype ct t (callView mt t u) ∨
    (t.sqtype = RO ∧ u.sqtype = RDM ∧ base_subtype ct t.sctype u.sctype)

theorem static_frame (mt : method_scope) (w : wf_r_config ct s r h)
    (val : runtime_getVal r j = some (Iot i)) (base : r_basetype h i = some c)
    (lookup : FindMethodWithName ct t.sctype m md) (get : static_getType s j = some t)
    (args : static_getType_list s zs = some ts) (rt : runtime_lookup_list r zs = some vs)
    (rcv : receiverCompatible ct mt t md.msignature.mreceiver)
    (sub : Forall2 (fun a b => qualified_type_subtype ct a (callView mt t b)) ts md.msignature.mparams) :
    wf_r_config ct (frame md.msignature) ⟨Iot i :: vs⟩ h := by
  obtain ⟨_, _, addr, mu⟩ := config_context w
  have recv : wf_r_typable ct h i t _ := config_get addr mu w get val
  obtain ⟨_, obj, _⟩ := Option.map_eq_some_iff.mp base
  obtain ⟨qt, mutEq⟩ := receiver_mutability_exists_from_bound (runtime_getObj_dom obj)
  have qual := runtime_qual mutEq recv
  obtain ⟨_, body⟩ := method_body_well_typed_by_find w.1 (senv_var_domain w.2.2.2.1 get) lookup
  apply config_of_values w.1 w.2.1 (stmt_typing_wf_env body) (i := i) rfl mutEq
  refine .cons ?_ ((runtime_lookup_list_preserves_typing addr mu w args rt).compose sub ?_)
  · rcases rcv with sub | ⟨_, eq, bs⟩
    · exact call_arg qual recv sub
    · obtain ⟨_, e, base, _⟩ := recv
      obtain ⟨_, he, rfl⟩ := Option.map_eq_some_iff.mp e
      simp [r_muttype, he] at mutEq
      refine ⟨_, e, .trans base bs, ?_⟩
      rw [eq, mutEq]
      cases qt <;> exact .inl trivial
  · intro v a b ok sub
    cases v with
    | Null_a => trivial
    | Iot _ => exact call_arg qual ok sub

theorem callee_frame_wf_abs (w : wf_r_config ct s r h)
    (val : runtime_getVal r j = some (Iot i)) (base : r_basetype h i = some c)
    (lookup : FindMethodWithName ct t.sctype m md) (get : static_getType s j = some t)
    (args : static_getType_list s zs = some ts) (_ : get_this_qualified_type s = some u)
    (rt : runtime_lookup_list r zs = some vs)
    (rcv : receiverCompatible ct AbstractState t md.msignature.mreceiver)
    (sub : Forall2 (fun a b => qualified_type_subtype ct a (vpa_mutability_tt_abstract_state t b))
      ts md.msignature.mparams) :
    wf_r_config ct (frame md.msignature) ⟨Iot i :: vs⟩ h :=
  static_frame AbstractState w val base lookup get args rt rcv sub

theorem callee_frame_wf_rs_ts (w : wf_r_config ct s r h)
    (val : runtime_getVal r j = some (Iot i)) (base : r_basetype h i = some c)
    (lookup : FindMethodWithName ct t.sctype m md) (get : static_getType s j = some t)
    (args : static_getType_list s zs = some ts) (_ : get_this_qualified_type s = some u)
    (rt : runtime_lookup_list r zs = some vs)
    (rcv : receiverCompatible ct ReadonlyState t md.msignature.mreceiver)
    (sub : Forall2 (fun a b => qualified_type_subtype ct a (vpa_mutability_tt_readonly_state t b))
      ts md.msignature.mparams) :
    wf_r_config ct (frame md.msignature) ⟨Iot i :: vs⟩ h :=
  static_frame ReadonlyState w val base lookup get args rt rcv sub

theorem typed_call_target (w : wf_r_config ct s r h)
    (ty : stmt_typing ct s mt (.SCall k m j zs) s') (val : runtime_getVal r j = some (Iot i))
    (base : r_basetype h i = some c) (dyn : FindMethodWithName ct c m md)
    (rt : runtime_lookup_list r zs = some vs) :
    ∃ d dc out, base_subtype ct c d ∧ find_class ct d = some dc ∧ md ∈ dc.body.methods ∧
      wf_method ct d md ∧ stmt_typing ct (frame md.msignature) md.msignature.mscope
        md.mbody.mbody_stmt out ∧ wf_r_config ct (frame md.msignature) ⟨Iot i :: vs⟩ h := by
  obtain ⟨d, dc, sub, find, mem, wf⟩ :=
    method_lookup_in_wellformed_inherited w.1 (r_basetype_in_dom w.2.1 base) dyn
  obtain ⟨out, body⟩ := method_body_well_typed_by_find w.1 (r_basetype_in_dom w.2.1 base) dyn
  refine ⟨d, dc, out, sub, find, mem, wf, body, ?_⟩
  cases ty with
  | call _ _ gy args _ stat _ _ recv arg _ =>
    have ref := runtime_call_signature_refines w gy val base dyn stat
    exact refinement_preserves_callee_frame ref (static_frame mt w val base stat gy args rt recv arg)
      base (by rw [wf_method_receiver_class wf]; exact sub)

theorem typed_call_has_wf_callee_frame (w : wf_r_config ct s r h)
    (ty : stmt_typing ct s mt (.SCall k m j zs) s') (val : runtime_getVal r j = some (Iot i))
    (base : r_basetype h i = some c) (dyn : FindMethodWithName ct c m md)
    (rt : runtime_lookup_list r zs = some vs) :
    ∃ out, stmt_typing ct (frame md.msignature) md.msignature.mscope md.mbody.mbody_stmt out ∧
      wf_r_config ct (frame md.msignature) ⟨Iot i :: vs⟩ h := by
  obtain ⟨_, _, _, _, _, _, _, body, cfg⟩ := typed_call_target w ty val base dyn rt
  exact ⟨_, body, cfg⟩

theorem safe_scope {target} (safe : readonly_state_method_scope mt) (sc : callScope mt target) :
    readonly_state_method_scope target := by
  rcases safe with rfl | rfl <;> exact readonly_state_submethod (by simp [readonly_state_method_scope]) sc.2.2

theorem typed_safe_call_runtime_no_mutable_roots (w : wf_r_config ct s r h)
    (ty : stmt_typing ct s mt (.SCall k m j zs) s') (safe : readonly_state_method_scope mt)
    (val : runtime_getVal r j = some (Iot i)) (base : r_basetype h i = some c)
    (dyn : FindMethodWithName ct c m md) : signature_has_no_mutable_roots md.msignature := by
  obtain ⟨_, _, _, _, _, wf⟩ := method_lookup_in_wellformed_inherited w.1 (r_basetype_in_dom w.2.1 base) dyn
  cases ty with
  | call _ _ gy _ _ stat _ _ _ _ sc =>
    apply wf_method_readonly_roots wf
    rw [runtime_call_scope_eq w gy val base dyn stat]
    exact safe_scope safe sc


theorem eval_ext (ev : eval_stmt ct r h st OK r' h') : preservesTypes h h' := by
  intro l rt eq
  obtain ⟨_, get, _⟩ := Option.map_eq_some_iff.mp eq
  exact eval_stmt_preserves_r_type ev eq (runtime_getObj_dom get)

theorem call_post {out : r_env} {v : value} (w : wf_r_config ct s r h)
    (ty : stmt_typing ct s mt (.SCall k m j zs) s') (val : runtime_getVal r j = some (Iot i))
    (base : r_basetype h i = some c) (dyn : FindMethodWithName ct c m md)
    (body : eval_stmt ct ⟨Iot i :: vs⟩ h md.mbody.mbody_stmt OK out h')
    (ret : runtime_getVal out md.mbody.mreturn = some v)
    (pres : ∀ post, stmt_typing ct (frame md.msignature) md.msignature.mscope md.mbody.mbody_stmt post →
      wf_r_config ct post out h') :
    wf_r_config ct s' (update_r_env_value r k v) h' := by
  obtain ⟨d, _, bs, _, _, wf⟩ := method_lookup_in_wellformed_inherited w.1 (r_basetype_in_dom w.2.1 base) dyn
  rw [← wf_method_receiver_class wf] at bs
  obtain ⟨_, post, _, tyBody, _, staticRet, retSub, _⟩ := wf
  have cfg := pres post tyBody
  obtain ⟨_, obj, _⟩ := Option.map_eq_some_iff.mp base
  obtain ⟨qt, mu⟩ := receiver_mutability_exists_from_bound (runtime_getObj_dom obj)
  have mu' := eval_stmt_preserves_r_muttype body mu (runtime_getObj_dom obj)
  have addr' := eval_stmt_preserves_receiver_addr_typed tyBody body (i := i) rfl
  have res := (config_get addr' mu' cfg staticRet ret).sub cfg.2.1 retSub
  obtain ⟨a, ctx, addr, caller⟩ := config_context w
  obtain ⟨_, get, _⟩ := Option.map_eq_some_iff.mp caller
  have caller' := eval_stmt_preserves_r_muttype body caller (runtime_getObj_dom get)
  have w' := config_lift w cfg.2.1 (eval_ext body)
  cases ty with
  | call _ gx gy _ _ stat ne result _ _ _ =>
    apply config_assign w' ne gx addr caller'
    have ref := runtime_call_signature_refines w gy val base dyn stat
    have recv := config_get addr caller' w' gy val
    have info := runtime_info w.2.1 base mu
    cases v with
    | Null_a => trivial
    | Iot l =>
      have lifted := refinement_preserves_return_typability ref
        (fun _ _ sub => runtime_qualifier_agrees_with_super_bound w.1 sub info) bs
        (show wf_r_typable ct h' l md.msignature.mret qt from res)
      cases mt <;> first | exact wf_r_typable_call_return_abstract mu' recv lifted result |
        exact wf_r_typable_call_return_readonly mu' recv lifted result

theorem preservation_pico (w : wf_r_config ct s r h) (ty : stmt_typing ct s mt st s')
    (ev : eval_stmt ct r h st OK r' h') : wf_r_config ct s' r' h' := by
  generalize eq : OK = res at ev
  induction ev generalizing s mt s' with
  | skip => exact preservation_skip ty w
  | decl none => exact preservation_local_ok w ty (.decl none)
  | assign old e => exact preservation_varass_ok w ty (.assign old e)
  | write x o f a y ok => exact preservation_fldwrite_ok w ty (.write x o f a y ok)
  | new addr args mu => exact preservation_new_ok w ty (.new addr args mu)
  | call val base dyn args body ret ih =>
    obtain ⟨_, _, cfg⟩ := typed_call_has_wf_callee_frame w ty val base dyn args
    exact call_post w ty val base dyn body ret (fun _ typed => ih cfg typed rfl)
  | seq _ _ ih jk =>
    cases ty with
    | seq _ fst snd => exact jk (ih w fst rfl) snd eq
  | _ => grind

end Pico
