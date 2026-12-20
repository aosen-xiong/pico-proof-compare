import Pico.ReadonlyStatePreservation

namespace Pico
open q q_r value eval_result method_scope a
variable {ct : class_table} {h h' : heap} {s s' : s_env} {r r' : r_env} {mt : method_scope}
  {x f y : Var} {st : stmt} {i j : Loc} {c d : class_name} {vs ws us : List value}
  {qr : q_r} {t : qualified_type}

variable {m : method_name} {zs : List Var} {md : method_def}

theorem transitive_state_statement_preservation
    (conf : env_respects_protected_set (reachable_locations_from_initial_env h r) s r)
    (w : wf_r_config ct s r h) (ty : stmt_typing ct s TransitiveState st s')
    (ev : eval_stmt ct r h st OK r' h')
    (_ : reachable_locations_from_initial_env h r i)
    (obj : runtime_getObj h i = some ⟨⟨qr, c⟩, vs⟩)
    (last : runtime_getObj h' i = some ⟨⟨qr, c⟩, ws⟩) :
    vs[f]? = ws[f]? := by
  obtain ⟨_, e, he⟩ := protected_slot conf w ty (.inr rfl) ev obj
    (f := f) (.inr (.inr (.inr rfl)))
  grind

theorem transitive_state_preservation (eq : st = .SCall x m y zs) (get : static_getType s y = some t)
    (lookup : FindMethodWithName ct t.sctype m md) (w : wf_r_config ct s r h)
    (ty : stmt_typing ct s TransitiveState st s')
    (ev : eval_stmt ct r h st OK r' h') (val : runtime_getVal r y = some (Iot i))
    (args : runtime_lookup_list r zs = some us)
    (reach : reachable_locations_from_vals h (Iot i :: us) j)
    (obj : runtime_getObj h j = some ⟨⟨qr, c⟩, vs⟩) :
    ∃ ws, runtime_getObj h' j = some ⟨⟨qr, c⟩, ws⟩ ∧ vs[f]? = ws[f]? :=
  call_protected_slot eq get lookup w ty (.inr rfl) ev val args reach obj (.inr (.inr (.inr rfl)))

theorem transitive_state_preservation_with_end (eq : st = .SCall x m y zs) (get : static_getType s y = some t)
    (lookup : FindMethodWithName ct t.sctype m md) (w : wf_r_config ct s r h)
    (ty : stmt_typing ct s TransitiveState st s')
    (ev : eval_stmt ct r h st OK r' h') (val : runtime_getVal r y = some (Iot i))
    (args : runtime_lookup_list r zs = some us)
    (reach : reachable_locations_from_vals h (Iot i :: us) j)
    (obj : runtime_getObj h j = some ⟨⟨qr, c⟩, vs⟩)
    (last : runtime_getObj h' j = some ⟨⟨qr, c⟩, ws⟩) : vs[f]? = ws[f]? := by
  obtain ⟨_, e, he⟩ := transitive_state_preservation (f := f) eq get lookup w ty ev val args reach obj
  grind

end Pico
