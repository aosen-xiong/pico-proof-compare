import Pico.Typing

namespace Pico

inductive reachable (h : heap) : Loc → Loc → Prop
  | refl {x} : x < h.length → reachable h x x
  | step {x y o f} : y < h.length → runtime_getObj h x = some o →
      getVal o.fields_map f = some (.Iot y) → reachable h x y
  | trans {x y z} : reachable h x y → reachable h y z → reachable h x z

def heap_edge (h : heap) (x y : Loc) :=
  ∃ o f, runtime_getObj h x = some o ∧ getVal o.fields_map f = some (.Iot y) ∧ y < h.length

inductive edge_path (h : heap) : Loc → Loc → List Loc → Prop
  | nil {x} : edge_path h x x []
  | cons {x y z xs} : heap_edge h x y → edge_path h y z xs → edge_path h x z (y :: xs)

section
variable {h : heap} {x y z : Loc} {xs ys : List Loc} {fuel : Nat}

theorem heap_edge_reachable (e : heap_edge h x y) : reachable h x y := by
  obtain ⟨_, _, obj, fld, dom⟩ := e
  exact .step dom obj fld

theorem heap_edge_target_dom (e : heap_edge h x y) : y < h.length := by
  obtain ⟨_, _, _, _, dom⟩ := e
  exact dom

theorem reachable_source_dom (r : reachable h x y) : x < h.length := by
  induction r with
  | refl d => exact d
  | step _ e _ => exact runtime_getObj_dom e
  | trans _ _ ih _ => exact ih

theorem edge_path_app (p : edge_path h x y xs) (q : edge_path h y z ys) :
    edge_path h x z (xs ++ ys) := by
  induction p with
  | nil => exact q
  | cons e _ ih => exact .cons e (ih q)

theorem edge_path_tail (p : edge_path h x y (z :: xs)) : edge_path h z y xs := by
  cases p; assumption

theorem reachable_edge_path (r : reachable h x y) : ∃ xs, edge_path h x y xs := by
  induction r with
  | refl => exact ⟨_, .nil⟩
  | step d e f => exact ⟨_, .cons ⟨_, _, e, f, d⟩ .nil⟩
  | trans _ _ ih jk => exact ⟨_, edge_path_app ih.choose_spec jk.choose_spec⟩

theorem edge_path_suffix {pre : List Loc} (p : edge_path h x y xs)
    (e : x :: xs = pre ++ z :: ys) : edge_path h z y ys := by
  induction pre generalizing x xs with
  | nil => cases e; exact p
  | cons a rest ih =>
    cases p with
    | nil => simp at e
    | cons _ tail => exact ih tail (List.cons.inj e).2

theorem edge_path_simplify (p : edge_path h x y xs) :
    ∃ ns, edge_path h x y ns ∧ (x :: ns).Nodup := by
  induction p with
  | nil => exact ⟨[], .nil, by simp⟩
  | @cons a b c _ e _ ih =>
    obtain ⟨ns, tail, nd⟩ := ih
    by_cases mem : a ∈ b :: ns
    · obtain ⟨pre, post, eq⟩ := List.mem_iff_append.mp mem
      rw [eq] at nd
      exact ⟨post, edge_path_suffix tail eq, (List.pairwise_append.mp nd).2.1⟩
    · exact ⟨_, .cons e tail, List.nodup_cons.mpr ⟨mem, nd⟩⟩

theorem edge_path_nodes_dom (p : edge_path h x y xs) (d : x < h.length) :
    Forall (fun i => i < h.length) (x :: xs) := by
  induction p with
  | nil => simpa [Forall] using d
  | cons e _ ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl | ht
    · exact d
    · exact ih (heap_edge_target_dom e) i ht

theorem simple_edge_path_length (p : edge_path h x y xs) (nd : (x :: xs).Nodup)
    (d : x < h.length) : xs.length < h.length := by
  have sub : x :: xs ⊆ List.range h.length :=
    fun {_} mem => List.mem_range.mpr (edge_path_nodes_dom p d _ mem)
  simpa [Nat.lt_iff_add_one_le] using nd.length_le_of_subset sub

def reachable_in (h : heap) : Nat → Loc → Loc → Prop
  | 0, a, b => a = b
  | n + 1, a, b => a = b ∨ ∃ j, heap_edge h a j ∧ reachable_in h n j b

theorem edge_path_reachable_in (p : edge_path h x y xs) (d : xs.length ≤ fuel) :
    reachable_in h fuel x y := by
  induction p generalizing fuel with
  | nil => cases fuel <;> simp [reachable_in]
  | cons e _ ih =>
    cases fuel with
    | zero => simp at d
    | succ n => exact Or.inr ⟨_, e, ih (Nat.le_of_succ_le_succ d)⟩

theorem reachable_in_reachable (d : x < h.length) (p : reachable_in h fuel x y) :
    reachable h x y := by
  induction fuel generalizing x with
  | zero => change x = y at p; subst y; exact .refl d
  | succ n ih =>
    rcases p with rfl | ⟨_, e, k⟩
    · exact .refl d
    · exact .trans (heap_edge_reachable e) (ih (heap_edge_target_dom e) k)

def exists_in_list_dec {A : Type} (P : A → Prop) (dec : DecidablePred P) (xs : List A) :
    Decidable (∃ x ∈ xs, P x) := by
  letI := dec
  infer_instance

def value_eq_dec : DecidableEq value := inferInstance

def field_ref_dec (fs : List value) (i : Loc) :
    Sum {f : Nat // fs[f]? = some (.Iot i)} (PLift (∀ f : Nat, fs[f]? ≠ some (.Iot i))) := by
  match fs with
  | [] => exact .inr ⟨by simp⟩
  | v :: vs =>
    by_cases e : v = .Iot i
    · exact .inl ⟨0, by simp [e]⟩
    · cases field_ref_dec vs i with
      | inl k => exact .inl ⟨k.val + 1, k.property⟩
      | inr ne =>
        refine .inr ⟨?_⟩
        intro f
        cases f with
        | zero => simpa using e
        | succ n => exact ne.down n

def heap_edge_dec (h : heap) (x y : Loc) : Decidable (heap_edge h x y) := by
  match he : runtime_getObj h x with
  | none => exact .isFalse (by simp [heap_edge, he])
  | some o =>
    if d : y < h.length then
      match field_ref_dec o.fields_map y with
      | .inl k => exact .isTrue ⟨o, k.val, he, k.property, d⟩
      | .inr ne =>
        apply isFalse
        rintro ⟨_, f, eq, fld, _⟩
        cases Option.some.inj (he.symm.trans eq)
        exact ne.down f fld
    else exact .isFalse (fun e => d (heap_edge_target_dom e))

def reachable_in_dec (h : heap) (n : Nat) (x y : Loc) : Decidable (reachable_in h n x y) :=
  match n with
  | 0 => decEq x y
  | k + 1 => by
    letI edge := heap_edge_dec h x
    letI recDec := fun i => reachable_in_dec h k i y
    apply decidable_of_iff (x = y ∨ ∃ j ∈ List.range h.length, heap_edge h x j ∧ reachable_in h k j y)
    rw [reachable_in]
    apply or_congr_right
    exact ⟨fun ⟨j, _, p⟩ => ⟨j, p⟩,
      fun ⟨j, e, p⟩ => ⟨j, List.mem_range.mpr (heap_edge_target_dom e), e, p⟩⟩

def reachable_dec (h : heap) (x y : Loc) : Decidable (reachable h x y) := by
  letI := reachable_in_dec h h.length x y
  apply decidable_of_iff (x < h.length ∧ reachable_in h h.length x y)
  refine ⟨fun ⟨d, p⟩ => reachable_in_reachable d p, fun r => ?_⟩
  have d := reachable_source_dom r
  obtain ⟨_, path⟩ := reachable_edge_path r
  obtain ⟨_, simple, nd⟩ := edge_path_simplify path
  exact ⟨d, edge_path_reachable_in simple (Nat.le_of_lt (simple_edge_path_length simple nd d))⟩

end
inductive reachable_abs (ct : class_table) (h : heap) : Loc → Loc → Prop
  | refl {x} : x < h.length → reachable_abs ct h x x
  | step {x y u c vs k} : y < h.length → runtime_getObj h x = some ⟨⟨u, c⟩, vs⟩ →
      getVal vs k = some (.Iot y) →
      (sf_mutability_rel ct c k .RDM_f ∨ sf_mutability_rel ct c k .Imm_f) →
      (sf_assignability_rel ct c k .RDA ∨ sf_assignability_rel ct c k .Final) →
      reachable_abs ct h x y
  | trans {x y z} : reachable_abs ct h x y → reachable_abs ct h y z → reachable_abs ct h x z

abbrev protected_locset := reachable_abs

end Pico
