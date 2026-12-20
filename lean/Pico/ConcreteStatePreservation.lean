import Pico.AbstractStatePreservation

namespace Pico
open q q_r value eval_result method_scope a
variable {ct : class_table} {h h' : heap} {s s' : s_env} {r r' : r_env} {mt : method_scope}
  {x f y : Var} {st : stmt} {i j : Loc} {c d : class_name} {vs ws us : List value}
  {qr : q_r} {t : qualified_type}

theorem concrete_state_preservation (root : runtime_getObj h i = some ⟨⟨Imm_r, d⟩, us⟩)
    (reach : reachable_abs ct h i j) (w : wf_r_config ct s r h)
    (ty : stmt_typing ct s ConcreteState st s') (ev : eval_stmt ct r h st OK r' h')
    (obj : runtime_getObj h j = some ⟨⟨qr, c⟩, vs⟩) :
    ∃ ws, runtime_getObj h' j = some ⟨⟨qr, c⟩, ws⟩ ∧ vs[f]? = ws[f]? := by
  obtain ⟨_, _, e⟩ := protected_locset_all_imm w root reach
  cases Option.some.inj (e.symm.trans obj)
  exact shallow_abstract_immutability obj w ty ev (.inr (.inr (.inl rfl)))

end Pico
