import Pico.ReadonlyHelper

namespace Pico
open q q_r value eval_result method_scope a
variable {ct : class_table} {h h' : heap} {s s' : s_env} {r r' : r_env} {mt : method_scope}
  {x f y : Var} {st : stmt} {i j : Loc} {c d : class_name} {vs ws us : List value}
  {qr : q_r} {t : qualified_type}

theorem readonly_state_statement_preservation
    (conf : env_respects_protected_set (reachable_locations_from_initial_env h r) s r)
    (w : wf_r_config ct s r h) (ty : stmt_typing ct s mt st s')
    (safe : readonly_state_method_scope mt) (ev : eval_stmt ct r h st OK r' h')
    (_ : reachable_locations_from_initial_env h r i)
    (obj : runtime_getObj h i = some ⟨⟨qr, c⟩, vs⟩)
    (last : runtime_getObj h' i = some ⟨⟨qr, c⟩, ws⟩)
    (prot : sf_assignability_rel ct c f Final ∨ sf_assignability_rel ct c f RDA) :
    vs[f]? = ws[f]? := by
  obtain ⟨_, e, he⟩ := protected_slot conf w ty safe ev obj (prot.imp_right Or.inl)
  grind

end Pico
