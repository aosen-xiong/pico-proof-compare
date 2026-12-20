import Pico.FrameColors

namespace Pico
open q q_r value eval_result method_scope a
variable {ct : class_table} {h h' : heap} {s s' : s_env} {r r' : r_env} {mt : method_scope}
  {x f y : Var} {st : stmt} {i j : Loc} {c d : class_name} {vs ws us : List value}
  {qr : q_r} {t : qualified_type}

def confined_loc (Q : Loc → Prop) (cutoff i : Loc) := Q i ∨ cutoff ≤ i

def raw_heap_edge (h : heap) (i j : Loc) :=
  ∃ o f, runtime_getObj h i = some o ∧ getVal o.fields_map f = some (Iot j)

def env_is_confined (Q : Loc → Prop) (n : Loc) (r : r_env) :=
  ∀ x i, runtime_getVal r x = some (Iot i) → confined_loc Q n i

def heap_is_confined (Q : Loc → Prop) (n : Loc) (h : heap) :=
  ∀ i j, confined_loc Q n i → raw_heap_edge h i j → confined_loc Q n j

def state_is_confined (Q : Loc → Prop) (n : Loc) (r : r_env) (h : heap) :=
  env_is_confined Q n r ∧ heap_is_confined Q n h

variable {Q : Loc → Prop} {n : Loc} {o : Obj} {v : value} {zs : List Var}

theorem wf_config_value_dom (w : wf_r_config ct s r h) (get : runtime_getVal r x = some (Iot i)) :
    i < h.length := by
  simpa [validValue] using Forall_nth_error w.2.2.1.2.2 get

theorem wf_raw_edge_target_dom (wh : wf_heap ct h) (e : raw_heap_edge h i j) : j < h.length := by
  obtain ⟨_, _, get, fld⟩ := e
  exact Palette.old_field_dom wh get fld

theorem initial_state_is_confined (w : wf_r_config ct s r h) :
    state_is_confined (reachable_locations_from_initial_env h r) h.length r h := by
  refine ⟨fun x i get => .inl ⟨x, i, get, .refl (wf_config_value_dom w get)⟩, ?_⟩
  rintro i j (⟨x, l, get, reach⟩ | late) edge
  · have d := wf_raw_edge_target_dom w.2.1 edge
    obtain ⟨_, _, obj, fld⟩ := edge
    exact .inl ⟨x, l, get, .trans reach (.step d obj fld)⟩
  · obtain ⟨_, _, obj, _⟩ := edge
    exact False.elim (Nat.not_lt_of_ge late (runtime_getObj_dom obj))

theorem eval_expr_preserves_confinement {e} (cfg : state_is_confined Q n r h)
    (ev : eval_expr ct r h e (Iot i) OK r h) : confined_loc Q n i := by
  cases ev with
  | var get => exact cfg.1 _ _ get
  | field val obj fld => exact cfg.2 _ _ (cfg.1 _ _ val) ⟨_, _, obj, fld⟩

theorem raw_edge_after_update {l} (get : runtime_getObj h l = some o)
    (edge : raw_heap_edge (update_field h l f v) i j) :
    raw_heap_edge h i j ∨ (i = l ∧ v = Iot j) := by
  obtain ⟨_, k, obj, fld⟩ := edge
  simp only [update_field, get] at obj
  by_cases eq : l = i
  · subst i
    rw [runtime_getObj_update_same _ _ _ (runtime_getObj_dom get)] at obj
    cases Option.some.inj obj
    change gget (update f v o.fields_map) k = some (Iot j) at fld
    by_cases same : f = k
    · subst k
      have d := gget_dom fld
      rw [update_length] at d
      exact .inr ⟨rfl, Option.some.inj ((update_same _ d).symm.trans fld)⟩
    · exact .inl ⟨_, _, get, (update_diff _ _ same).symm.trans fld⟩
  · exact .inl ⟨_, _, (runtime_getObj_update_diff _ _ _ _ eq).symm.trans obj, fld⟩

theorem raw_edge_after_append (edge : raw_heap_edge (h ++ [o]) i j) :
    raw_heap_edge h i j ∨ (i = h.length ∧ ∃ f, getVal o.fields_map f = some (Iot j)) := by
  obtain ⟨_, f, obj, fld⟩ := edge
  by_cases old : i < h.length
  · exact .inl ⟨_, f, (heap_extension_preserves_objects _ old).symm.trans obj, fld⟩
  · have d := runtime_getObj_dom obj
    simp only [List.length_append, List.length_singleton] at d
    have : i = h.length := Nat.le_antisymm (Nat.le_of_lt_succ d) (Nat.le_of_not_gt old)
    subst i
    cases Option.some.inj (obj.symm.trans List.getElem?_concat_length)
    exact .inr ⟨rfl, f, fld⟩

theorem env_confined_lookup_list (cfg : env_is_confined Q n r)
    (args : runtime_lookup_list r zs = some vs) (get : vs[x]? = some (Iot i)) : confined_loc Q n i := by
  obtain ⟨_, _, val⟩ := runtime_lookup_list_nth_zs args get
  exact cfg _ _ val

theorem env_confined_update (cfg : env_is_confined Q n r)
    (ok : match v with | Null_a => True | Iot i => confined_loc Q n i) :
    env_is_confined Q n (update_r_env_value r x v) := by
  intro j l get
  by_cases same : x = j
  · subst j
    change (r.vars.set x v)[x]? = _ at get
    rw [List.getElem?_set, ite_eq_left rfl] at get
    split at get
    · cases Option.some.inj get; exact ok
    · contradiction
  · rw [runtime_getVal_update_diff _ _ _ _ same] at get
    exact cfg _ _ get

theorem frame_confined (cfg : state_is_confined Q n r h)
    (val : runtime_getVal r x = some (Iot i)) (args : runtime_lookup_list r zs = some vs) :
    state_is_confined Q n ⟨Iot i :: vs⟩ h := by
  refine ⟨?_, cfg.2⟩
  intro k j get
  cases k with
  | zero => cases Option.some.inj (show some (Iot i) = some (Iot j) from get); exact cfg.1 _ _ val
  | succ k => exact env_confined_lookup_list (x := k) cfg.1 args get

theorem eval_stmt_preserves_confinement {res} (le : n ≤ h.length) (cfg : state_is_confined Q n r h)
    (ev : eval_stmt ct r h st res r' h') : state_is_confined Q n r' h' := by
  induction ev with
  | @decl r h _ _ _ =>
    refine ⟨?_, cfg.2⟩
    intro x i get
    change (r.vars ++ [Null_a])[x]? = _ at get
    by_cases old : x < r.vars.length
    · rw [List.getElem?_append_left old] at get
      exact cfg.1 _ _ get
    · have d := gget_dom get
      simp only [List.length_append, List.length_singleton] at d
      have : x = r.vars.length := Nat.le_antisymm (Nat.le_of_lt_succ d) (Nat.le_of_not_gt old)
      subst x
      rw [List.getElem?_concat_length] at get
      cases get
  | @assign _ _ _ _ _ v _ e =>
    refine ⟨env_confined_update cfg.1 ?_, cfg.2⟩
    cases v with
    | Null_a => trivial
    | Iot _ => exact eval_expr_preserves_confinement cfg e
  | write _ get _ _ vy _ =>
    refine ⟨cfg.1, ?_⟩
    intro i j ci edge
    rcases raw_edge_after_update get edge with old | ⟨_, rfl⟩
    · exact cfg.2 _ _ ci old
    · exact cfg.1 _ _ vy
  | new _ args _ =>
    refine ⟨env_confined_update cfg.1 (Or.inr le), ?_⟩
    intro i j ci edge
    rcases raw_edge_after_append edge with old | ⟨_, _, fld⟩
    · exact cfg.2 _ _ ci old
    · exact env_confined_lookup_list cfg.1 args fld
  | @call _ _ _ _ _ _ _ _ _ _ _ _ v val _ _ args _ ret ih =>
    have post := ih le (frame_confined cfg val args)
    refine ⟨env_confined_update cfg.1 ?_, post.2⟩
    cases v with
    | Null_a => trivial
    | Iot _ => exact post.1 _ _ ret
  | callFail val _ _ args _ _ ih => exact ih le (frame_confined cfg val args)
  | seq first _ ih jk => exact jk (Nat.le_trans le (heap_grows first)) (ih le cfg)
  | seqFail _ _ ih => exact ih le cfg
  | _ => exact cfg

theorem confined_eval_preserves_old_object (le : n ≤ h.length) (cfg : state_is_confined Q n r h)
    (ev : eval_stmt ct r h st OK r' h') (get : runtime_getObj h i = some ⟨⟨qr,c⟩,vs⟩)
    (last : runtime_getObj h' i = some ⟨⟨qr,c⟩,ws⟩) (old : i < n) (away : ¬ Q i) : vs = ws := by
  generalize eq : OK = res at ev
  induction ev generalizing vs ws with
  | write vx obj _ _ _ _ =>
    have ne := show ∀ l, confined_loc Q n l → l ≠ i from by
      rintro _ (mem | late) rfl
      · exact away mem
      · exact Nat.not_lt_of_ge late old
    simp only [update_field, obj] at last
    rw [runtime_getObj_update_diff _ _ _ _ (ne _ (cfg.1 _ _ vx))] at last
    grind
  | new =>
    rw [heap_extension_preserves_objects _ (runtime_getObj_dom get)] at last
    grind
  | call val _ _ args _ _ ih => exact ih le (frame_confined cfg val args) get last rfl
  | seq first _ ih jk =>
    obtain ⟨_, mid⟩ := runtime_preserves_r_type_heap get first
    exact (ih le cfg get mid rfl).trans (jk (Nat.le_trans le (heap_grows first))
      (eval_stmt_preserves_confinement le cfg first) mid last eq)
  | _ => grind

theorem eval_preserves_old_unreachable_object (w : wf_r_config ct s r h)
    (ev : eval_stmt ct r h st OK r' h') (get : runtime_getObj h i = some ⟨⟨qr,c⟩,vs⟩)
    (last : runtime_getObj h' i = some ⟨⟨qr,c⟩,ws⟩)
    (away : ¬ reachable_locations_from_initial_env h r i) : vs = ws :=
  confined_eval_preserves_old_object (Nat.le_refl _) (initial_state_is_confined w) ev get last
    (runtime_getObj_dom get) away

end Pico
