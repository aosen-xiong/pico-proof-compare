import Pico.FrameColors

namespace Pico
open q q_r value eval_result method_scope a
variable {ct : class_table} {h h' : heap} {s s' : s_env} {r r' : r_env} {mt : method_scope}
  {x f y : Var} {st : stmt} {i j : Loc} {c d : class_name} {vs ws us : List value}
  {qr : q_r} {t : qualified_type}

def env_respects_protected_set (p : Loc → Prop) (s : s_env) (r : r_env) :=
  ∀ x l t, static_getType s x = some t → runtime_getVal r x = some (Iot l) →
    p l → is_nonmutable_qualifier t.sqtype

theorem extract_receiver_from_wf_config (w : wf_r_config ct s r h) :
    ∃ i ctx, get_this_var_mapping r.vars = some i ∧ i < h.length ∧ r_muttype h i = some ctx := by
  obtain ⟨_, _, addr, mu⟩ := config_context w
  obtain ⟨_, e, _⟩ := Option.map_eq_some_iff.mp mu
  exact ⟨_, _, addr, runtime_getObj_dom e, mu⟩

theorem subtype_safe_implies_safe {u} (sub : qualified_type_subtype ct t u)
    (safe : is_nonmutable_qualifier t.sqtype) : is_nonmutable_qualifier u.sqtype := by
  have qs := qualified_type_subtype_q_subtype sub
  generalize t.sqtype = a₁, u.sqtype = a₂ at *
  cases qs <;> simp_all [is_nonmutable_qualifier]

theorem reachable_dom (reach : reachable h i j) : j < h.length := by
  induction reach <;> assumption

theorem confinement_from_all_readonly_env (_ : wf_r_config ct s r h)
    (all : ∀ y t, static_getType s y = some t → is_nonmutable_qualifier t.sqtype) :
    env_respects_protected_set (reachable_locations_from_initial_env h r) s r :=
  fun _ _ _ st _ _ => all _ _ st

theorem runtime_getObj_app_left_equal (extra : Obj) (dom : i < h.length) :
    runtime_getObj h i = runtime_getObj (h ++ [extra]) i :=
  (heap_extension_preserves_objects extra dom).symm

theorem reachable_locations_from_initial_env_dom (mem : reachable_locations_from_initial_env h r i) :
    i < h.length := by
  obtain ⟨_, _, _, reach⟩ := mem
  exact reachable_dom reach

def initialPalette : Palette where
  Label := Bool
  zero := false
  top := true
  root := false
  link a b := a = true → b = true
  fresh := by decide
  self _ := id
  fromZero _ := by simp
  fromRoot := by simp
  closed _ e := e rfl

theorem protected_slot
    (conf : env_respects_protected_set (reachable_locations_from_initial_env h r) s r)
    (w : wf_r_config ct s r h) (ty : stmt_typing ct s mt st s')
    (safe : readonly_state_method_scope mt) (ev : eval_stmt ct r h st OK r' h')
    (obj : runtime_getObj h i = some ⟨⟨qr, c⟩, vs⟩)
    (prot : protected_field_condition ct c f mt) :
    ∃ ws, runtime_getObj h' i = some ⟨⟨qr, c⟩, ws⟩ ∧ vs[f]? = ws[f]? := by
  have heap : initialPalette.heapOK ct h (fun _ => false) := by
    refine ⟨fun _ _ => rfl, ?_⟩
    intro _ _ _ fd _ _ _ _
    cases fd.ftype.mutability <;> first | rfl | trivial | exact initialPalette.self _
  have env : initialPalette.envOK s r (fun _ => false) := by
    intro x t l st val
    have dom := Forall_nth_error w.2.2.1.2.2 val
    simp [validValue] at dom
    have ok := conf x l t st val ⟨x, l, val, .refl dom⟩
    rcases ok with e | e | e | e <;> rw [e] <;> first | trivial | rfl
  exact Palette.preserve_slot w heap env (fun _ _ _ => rfl) safe ty ev initialPalette.fresh obj prot

end Pico
