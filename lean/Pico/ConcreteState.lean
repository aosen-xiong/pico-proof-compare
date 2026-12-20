import Pico.Properties

namespace Pico
open q q_r value eval_result method_scope a
variable {ct : class_table} {h h' : heap} {s s' : s_env} {r r' : r_env} {mt : method_scope}
  {x f y : Var} {st : stmt} {i j : Loc} {c d : class_name} {vs ws us : List value}
  {qr : q_r} {t : qualified_type}

theorem wf_config_variable_typable (w : wf_r_config ct s r h) (st : static_getType s x = some t)
    (rt : runtime_getVal r x = some (Iot i)) : ∃ ctx, wf_r_typable ct h i t ctx := by
  obtain ⟨_, _, addr, mu⟩ := config_context w
  exact ⟨_, config_get addr mu w st rt⟩

theorem concrete_assignability_field_write_requires_mutable_receiver
    (strict : strict_assignability_method_scope mt) (ty : stmt_typing ct s mt (.SFldWrite x f y) s') :
    ∃ t, static_getType s x = some t ∧ t.sqtype = Mut := by
  cases ty with
  | @write _ _ _ _ _ tx _ _ _ k _ get _ _ _ _ _ allowed =>
    refine ⟨_, get, ?_⟩
    generalize tx.sqtype = u at *
    rcases strict with rfl | rfl <;> cases u <;> cases k <;> first | rfl | contradiction

theorem transitive_state_field_write_requires_mutable_receiver
    (ty : stmt_typing ct s TransitiveState (.SFldWrite x f y) s') :
    ∃ t, static_getType s x = some t ∧ t.sqtype = Mut :=
  concrete_assignability_field_write_requires_mutable_receiver (.inr rfl) ty

theorem concrete_assignability_write_cannot_target_immutable
    (strict : strict_assignability_method_scope mt) (w : wf_r_config ct s r h)
    (ty : stmt_typing ct s mt (.SFldWrite x f y) s') (rt : runtime_getVal r x = some (Iot i))
    (obj : runtime_getObj h i = some ⟨⟨Imm_r, c⟩, vs⟩) : False := by
  obtain ⟨_, st, eq⟩ := concrete_assignability_field_write_requires_mutable_receiver strict ty
  obtain ⟨_, _, e, _, qual⟩ := wf_config_variable_typable w st rt
  simp [r_type, obj] at e
  subst_vars
  simp [eq, qualifier_typable_context, vpa_mutability_runtime, qualifier_typable_heap] at qual

theorem concrete_state_write_cannot_target_immutable (w : wf_r_config ct s r h)
    (ty : stmt_typing ct s ConcreteState (.SFldWrite x f y) s') (rt : runtime_getVal r x = some (Iot i))
    (obj : runtime_getObj h i = some ⟨⟨Imm_r, c⟩, vs⟩) : False :=
  concrete_assignability_write_cannot_target_immutable (.inl rfl) w ty rt obj

theorem transitive_state_write_cannot_target_immutable (w : wf_r_config ct s r h)
    (ty : stmt_typing ct s TransitiveState (.SFldWrite x f y) s') (rt : runtime_getVal r x = some (Iot i))
    (obj : runtime_getObj h i = some ⟨⟨Imm_r, c⟩, vs⟩) : False :=
  concrete_assignability_write_cannot_target_immutable (.inr rfl) w ty rt obj

end Pico
