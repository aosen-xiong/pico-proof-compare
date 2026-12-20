import Pico.Preservation

namespace Pico
open q q_r value eval_result method_scope a
variable {ct : class_table} {h h' : heap} {s s' : s_env} {r r' : r_env} {mt : method_scope}
  {x f y : Var} {st : stmt}

theorem write_runtime_allowed {qt ctx : q_r} {u : q} {k : a}
    (ok : qualifier_typable_context qt u ctx) (allow : slotView mt u k = Assignable) :
    runtime_vpa_assignability qt k = Assignable := by
  cases k <;> cases qt <;> first | rfl | skip
  all_goals cases mt <;> cases u <;> first | contradiction |
    simp [qualifier_typable_context, qualifier_typable_heap, vpa_mutability_runtime] at ok

theorem well_typed_field_write_no_mutation_exp (w : wf_r_config ct s r h)
    (ty : stmt_typing ct s mt (.SFldWrite x f y) s')
    (ev : eval_stmt ct r h (.SFldWrite x f y) MUTATIONEXP r h) : False := by
  cases ty with
  | write _ gx _ _ _ slot _ allow =>
    cases ev with
    | mutation val obj _ dyn _ final =>
      obtain ⟨_, _, addr, mu⟩ := config_context w
      obtain ⟨_, e, base, qual⟩ := config_get addr mu w gx val
      simp [r_type, obj] at e
      subst_vars
      cases sf_assignability_consistent_subtype w.1 base dyn slot
      have := write_runtime_allowed qual allow
      grind

theorem well_typed_no_mutation_exp (w : wf_r_config ct s r h) (ty : stmt_typing ct s mt st s')
    (ev : eval_stmt ct r h st MUTATIONEXP r' h') : False := by
  generalize eq : MUTATIONEXP = res at ev
  induction ev generalizing s mt s' with
  | mutation vx obj field slot vy final =>
    exact well_typed_field_write_no_mutation_exp w ty (.mutation vx obj field slot vy final)
  | callFail val base dyn args _ _ ih =>
    obtain ⟨_, typed, cfg⟩ := typed_call_has_wf_callee_frame w ty val base dyn args
    exact ih cfg typed eq
  | seqFail _ _ ih =>
    cases ty with
    | seq _ fst _ => exact ih w fst eq
  | seq ev _ _ jk =>
    cases ty with
    | seq _ fst snd => exact jk (preservation_pico w fst ev) snd eq
  | _ => contradiction

end Pico
