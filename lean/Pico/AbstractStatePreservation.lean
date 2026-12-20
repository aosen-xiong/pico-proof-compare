import Pico.ConcreteState
import Pico.Preservation

namespace Pico
open q q_r value eval_result method_scope a
variable {ct : class_table} {h h' : heap} {s s' : s_env} {r r' : r_env} {mt : method_scope}
  {x f y : Var} {st : stmt} {i j : Loc} {c d : class_name} {vs ws us : List value}
  {qr : q_r} {t : qualified_type}

def protected_field_condition (ct : class_table) (c : class_name) (f : Var) (mt : method_scope) :=
  sf_assignability_rel ct c f Final ∨ sf_assignability_rel ct c f RDA ∨
    strict_assignability_method_scope mt

theorem call_scope_sub {target} (sc : callScope mt target) : method_scope_subtype target mt := by
  cases mt with
  | AbstractState => cases target <;> constructor
  | ConcreteState => exact sc
  | ReadonlyState | TransitiveState => exact sc.2.2

theorem dynamic_scope {m zs md} (w : wf_r_config ct s r h)
    (ty : stmt_typing ct s mt (.SCall x m y zs) s') (val : runtime_getVal r y = some (Iot i))
    (base : r_basetype h i = some c) (dyn : FindMethodWithName ct c m md) :
    method_scope_subtype md.msignature.mscope mt := by
  cases ty with
  | call _ _ gy _ _ stat _ _ _ _ sc =>
    rw [runtime_call_scope_eq w gy val base dyn stat]
    exact call_scope_sub sc

theorem protected_sub {target} (p : protected_field_condition ct c f mt)
    (sub : method_scope_subtype target mt) : protected_field_condition ct c f target := by
  rcases p with e | e | e
  · exact .inl e
  · exact .inr (.inl e)
  · exact .inr (.inr (concrete_assignability_submethod e sub))

theorem shallow_abstract_immutability
    (obj : runtime_getObj h i = some ⟨⟨Imm_r, c⟩, vs⟩) (w : wf_r_config ct s r h)
    (ty : stmt_typing ct s mt st s') (ev : eval_stmt ct r h st OK r' h')
    (prot : protected_field_condition ct c f mt) :
    ∃ ws, runtime_getObj h' i = some ⟨⟨Imm_r, c⟩, ws⟩ ∧ vs[f]? = ws[f]? := by
  generalize eq : OK = res at ev
  induction ev generalizing s s' mt vs with
  | @write r h x g y l o k old v val get slot dyn vy allowed =>
    unfold update_field
    rw [get]
    by_cases same : l = i
    · subst l
      cases Option.some.inj (get.symm.trans obj)
      refine ⟨update g v vs, runtime_getObj_update_same _ _ _ (runtime_getObj_dom obj), ?_⟩
      by_cases fg : g = f
      · subst g
        exfalso
        rcases prot with slot | slot | strict
        · cases sf_assignability_deterministic_rel dyn slot
          contradiction
        · cases sf_assignability_deterministic_rel dyn slot
          contradiction
        · exact concrete_assignability_write_cannot_target_immutable strict w ty val obj
      · exact (update_diff _ _ fg).symm
    · exact ⟨_, (runtime_getObj_update_diff _ _ _ _ same).trans obj, rfl⟩
  | new => exact ⟨_, runtime_getObj_app_left _ (runtime_getObj_dom obj) obj, rfl⟩
  | call val base dyn args _ _ ih =>
    obtain ⟨_, body, cfg⟩ := typed_call_has_wf_callee_frame w ty val base dyn args
    exact ih obj cfg body (protected_sub prot (dynamic_scope w ty val base dyn)) rfl
  | seq ev _ ih jk =>
    cases ty with
    | seq _ fst snd =>
      obtain ⟨_, mid, left⟩ := ih obj w fst prot rfl
      obtain ⟨_, last, right⟩ := jk mid (preservation_pico w fst ev) snd prot eq
      exact ⟨_, last, left.trans right⟩
  | _ => first | contradiction | exact ⟨_, obj, rfl⟩ | grind

theorem shallow_abstract_immutability_with_end
    (obj : runtime_getObj h i = some ⟨⟨Imm_r, c⟩, vs⟩) (w : wf_r_config ct s r h)
    (ty : stmt_typing ct s mt st s') (ev : eval_stmt ct r h st OK r' h')
    (last : runtime_getObj h' i = some ⟨⟨Imm_r, c⟩, ws⟩)
    (prot : protected_field_condition ct c f mt) : vs[f]? = ws[f]? := by
  obtain ⟨_, e, he⟩ := shallow_abstract_immutability obj w ty ev prot
  grind

theorem imm_step_preserves_imm (w : wf_r_config ct s r h)
    (obj : runtime_getObj h i = some ⟨⟨Imm_r, c⟩, vs⟩) (_ : j < h.length)
    (fld : getVal vs f = some (Iot j))
    (hm : sf_mutability_rel ct c f .RDM_f ∨ sf_mutability_rel ct c f .Imm_f) :
    ∃ d ws, runtime_getObj h j = some ⟨⟨Imm_r, d⟩, ws⟩ := by
  obtain ⟨_, e, _, _, cf, _, fields⟩ := w.2.1 i (runtime_getObj_dom obj)
  cases Option.some.inj (e.symm.trans obj)
  have witness : ∃ fd, FieldLookup ct c f fd ∧
      (fd.ftype.mutability = .RDM_f ∨ fd.ftype.mutability = .Imm_f) := by
    rcases hm with ⟨fd, h, eq⟩ | ⟨fd, h, eq⟩
    · exact ⟨_, h, .inl eq⟩
    · exact ⟨_, h, .inr eq⟩
  obtain ⟨fd, ⟨cf', found⟩, mutEq⟩ := witness
  cases collect_fields_deterministic_rel cf cf'
  obtain ⟨_, rt, _, qual⟩ := Forall2_nth_error fields fld found
  obtain ⟨⟨⟨qv, d⟩, ws⟩, get, rfl⟩ := Option.map_eq_some_iff.mp rt
  cases qv with
  | Imm_r => exact ⟨_, _, get⟩
  | Mut_r => rcases mutEq with he | he <;> rw [he] at qual <;> contradiction

theorem reachable_abs_from_imm_points_to_imm (w : wf_r_config ct s r h)
    (obj : runtime_getObj h i = some ⟨⟨Imm_r, c⟩, vs⟩) (reach : reachable_abs ct h i j) :
    ∃ d ws, runtime_getObj h j = some ⟨⟨Imm_r, d⟩, ws⟩ := by
  induction reach generalizing c vs with
  | refl => exact ⟨_, _, obj⟩
  | step dom get fld hm _ =>
    cases Option.some.inj (get.symm.trans obj)
    exact imm_step_preserves_imm w obj dom fld hm
  | trans _ _ ih jk =>
    obtain ⟨_, _, e⟩ := ih obj
    exact jk e

theorem protected_locset_all_imm (w : wf_r_config ct s r h)
    (obj : runtime_getObj h i = some ⟨⟨Imm_r, c⟩, vs⟩) (reach : protected_locset ct h i j) :
    ∃ d ws, runtime_getObj h j = some ⟨⟨Imm_r, d⟩, ws⟩ :=
  reachable_abs_from_imm_points_to_imm w obj reach

theorem abstract_state_preservation (root : runtime_getObj h i = some ⟨⟨Imm_r, d⟩, us⟩)
    (reach : reachable_abs ct h i j) (w : wf_r_config ct s r h) (ty : stmt_typing ct s mt st s')
    (ev : eval_stmt ct r h st OK r' h') (obj : runtime_getObj h j = some ⟨⟨qr, c⟩, vs⟩)
    (prot : sf_assignability_rel ct c f Final ∨ sf_assignability_rel ct c f RDA) :
    ∃ ws, runtime_getObj h' j = some ⟨⟨qr, c⟩, ws⟩ ∧ vs[f]? = ws[f]? := by
  obtain ⟨_, _, e⟩ := protected_locset_all_imm w root reach
  cases Option.some.inj (e.symm.trans obj)
  exact shallow_abstract_immutability obj w ty ev (prot.imp_right Or.inl)

theorem abstract_state_preservation_with_end (root : runtime_getObj h i = some ⟨⟨Imm_r, d⟩, us⟩)
    (reach : reachable_abs ct h i j) (w : wf_r_config ct s r h) (ty : stmt_typing ct s mt st s')
    (ev : eval_stmt ct r h st OK r' h') (obj : runtime_getObj h j = some ⟨⟨qr, c⟩, vs⟩)
    (last : runtime_getObj h' j = some ⟨⟨qr, c⟩, ws⟩)
    (prot : sf_assignability_rel ct c f Final ∨ sf_assignability_rel ct c f RDA) :
    vs[f]? = ws[f]? := by
  obtain ⟨_, e, he⟩ := abstract_state_preservation root reach w ty ev obj prot
  grind

end Pico
