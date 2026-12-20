import Pico.Syntax

namespace Pico
variable {A B : Type}

abbrev gget (xs : List A) (i : Nat) := xs[i]?
abbrev runtime_getObj (h : heap) := gget h
abbrev getVal (vs : List value) := gget vs
abbrev runtime_getVal (r : r_env) := getVal r.vars
abbrev static_getType (s : s_env) := gget s
abbrev mapM (f : A → Option B) (xs : List A) := xs.mapM f
abbrev static_getType_list (s : s_env) := mapM (static_getType s)
abbrev runtime_lookup_list (r : r_env) := mapM (runtime_getVal r)

theorem static_getType_list_preserves_length {s : s_env} {args : List Loc} {ts}
    (h : static_getType_list s args = some ts) : ts.length = args.length := by
  induction args generalizing ts with
  | nil => simp [static_getType_list, mapM] at h; subst ts; rfl
  | cons i xs ih =>
    change List.mapM (static_getType s) (i :: xs) = some ts at h
    rw [List.mapM_cons] at h
    cases hi : static_getType s i <;> cases ht : List.mapM (static_getType s) xs <;>
      simp [hi, ht] at h
    subst ts
    exact congrArg Nat.succ (ih ht)

def forallb2 (f : A → B → Bool) : List A → List B → Bool
  | [], [] => true
  | x :: xs, y :: ys => f x y && forallb2 f xs ys
  | _, _ => false

abbrev update (i : Nat) (v : A) (xs : List A) := xs.set i v
def update_r_env_value (r : r_env) (i : Loc) (v : value) : r_env := ⟨r.vars.set i v⟩

theorem update_same {i : Nat} (v : A) {xs : List A} (h : i < xs.length) :
    gget (update i v xs) i = some v := List.getElem?_set_self h

theorem update_diff {i j : Nat} (v : A) (xs : List A) (h : i ≠ j) :
    gget (update i v xs) j = gget xs j := List.getElem?_set_ne h

theorem update_length (i : Nat) (v : A) (xs : List A) :
    (update i v xs).length = xs.length := List.length_set

theorem gget_dom {xs : List A} {i : Loc} {x} (h : gget xs i = some x) : i < xs.length :=
  (List.getElem?_eq_some_iff.mp h).choose

theorem gget_not_dom {xs : List A} {i : Loc} (h : gget xs i = none) : i ≥ xs.length :=
  List.getElem?_eq_none_iff.mp h

theorem gget_Some {xs : List A} {i : Nat} (h : i < xs.length) : ∃ x, gget xs i = some x :=
  ⟨xs[i], List.getElem?_eq_getElem h⟩

abbrev find_class (ct : class_table) := gget ct
def bound (ct : class_table) (c : class_name) := (find_class ct c).map (·.signature.class_qualifier)

theorem runtime_getObj_dom {r : heap} {i x} (h : runtime_getObj r i = some x) :
    i < r.length := gget_dom h

theorem runtime_getObj_not_dom {r : heap} {i} (h : runtime_getObj r i = none) :
    i ≥ r.length := gget_not_dom h

theorem runtime_getObj_update_same (r : heap) (i : Loc) (v : Obj) (h : i < r.length) :
    runtime_getObj (update i v r) i = some v := update_same v h

theorem runtime_getObj_update_diff (r : heap) (i j : Loc) (v : Obj) (h : i ≠ j) :
    runtime_getObj (update i v r) j = runtime_getObj r j := update_diff v r h

theorem runtime_getObj_last (r : heap) (c : runtime_type) (vs : fields_mapping) :
    runtime_getObj (r ++ [⟨c, vs⟩]) r.length = some ⟨c, vs⟩ :=
  List.getElem?_concat_length

theorem runtime_getObj_last2 (r : heap) (c : runtime_type) (vs : fields_mapping) {i} (h : i < r.length) :
    runtime_getObj (r ++ [⟨c, vs⟩]) i = runtime_getObj r i :=
  List.getElem?_append_left h

theorem runtime_getVal_dom {r : r_env} {i x} (h : runtime_getVal r i = some x) :
    i < r.vars.length := gget_dom h

theorem runtime_getVal_not_dom {r : r_env} {i} (h : runtime_getVal r i = none) :
    i ≥ r.vars.length := gget_not_dom h

theorem runtime_getVal_update_same (r : r_env) (i : Loc) (v : value) (h : i < r.vars.length) :
    runtime_getVal (update_r_env_value r i v) i = some v := update_same v h

theorem runtime_getVal_update_diff (r : r_env) (i j : Loc) (v : value) (h : i ≠ j) :
    runtime_getVal (update_r_env_value r i v) j = runtime_getVal r j := update_diff v r.vars h

theorem runtime_getVal_last (r : r_env) (v : value) :
    runtime_getVal (set_vars r (r.vars ++ [v])) r.vars.length = some v :=
  List.getElem?_concat_length

theorem runtime_getVal_last2 (r : r_env) (v : value) {i} (h : i < r.vars.length) :
    runtime_getVal (set_vars r (r.vars ++ [v])) i = runtime_getVal r i :=
  List.getElem?_append_left h

theorem getVal_dom {r : List value} {i x} (h : getVal r i = some x) :
    i < r.length := gget_dom h

theorem getVal_not_dom {r : List value} {i} (h : getVal r i = none) :
    i ≥ r.length := gget_not_dom h

theorem static_getType_dom {r : s_env} {i x} (h : static_getType r i = some x) :
    i < r.length := gget_dom h

theorem static_getType_not_dom {r : s_env} {i} (h : static_getType r i = none) :
    i ≥ r.length := gget_not_dom h

theorem static_getType_last (r : s_env) (v : qualified_type) :
    static_getType (r ++ [v]) r.length = some v :=
  List.getElem?_concat_length

theorem find_class_dom {r : class_table} {i x} (h : find_class r i = some x) :
    i < r.length := gget_dom h

theorem find_class_Some {ct : class_table} {c} (h : c < ct.length) :
    ∃ d, find_class ct c = some d := gget_Some h

theorem runtime_getObj_Some {σ : heap} {i} (h : i < σ.length) :
    ∃ c vs, runtime_getObj σ i = some ⟨c, vs⟩ := by
  obtain ⟨⟨c, vs⟩, he⟩ := gget_Some h
  exact ⟨c, vs, he⟩

theorem nth_error_Some_exists {xs : List A} {i} (h : i < xs.length) :
    ∃ x, xs[i]? = some x := gget_Some h

abbrev Forall (P : A → Prop) (xs : List A) := ∀ x ∈ xs, P x

theorem Forall_nth_error {P : A → Prop} {xs : List A} {i : Nat} {x}
    (hp : Forall P xs) (h : xs[i]? = some x) : P x :=
  hp x (List.mem_of_getElem? h)

theorem Forall_update {P : A → Prop} {xs : List A} {i : Nat} {v}
    (hp : Forall P xs) (hv : P v) (_ : i < xs.length) : Forall P (update i v xs) := by
  intro x hx
  rcases List.mem_or_eq_of_mem_set hx with h | rfl
  · exact hp x h
  · exact hv

inductive Forall2 (P : A → B → Prop) : List A → List B → Prop
  | nil : Forall2 P [] []
  | cons {x y xs ys} : P x y → Forall2 P xs ys → Forall2 P (x :: xs) (y :: ys)

theorem Forall2_nth_error {P : A → B → Prop} {xs ys} {i : Nat} {x y}
    (hp : Forall2 P xs ys) (hx : xs[i]? = some x) (hy : ys[i]? = some y) : P x y := by
  induction hp generalizing i with
  | nil => simp at hx
  | cons h _ ih =>
    cases i with
    | zero => simp at hx hy; exact hx ▸ hy ▸ h
    | succ i => exact ih hx hy

theorem Forall2_update {P : A → B → Prop} {xs ys} {i : Nat} {x}
    (hp : Forall2 P xs ys) (hi : i < ys.length)
    (h : ∀ y, ys[i]? = some y → P x y) : Forall2 P (update i x xs) ys := by
  induction hp generalizing i with
  | nil => simp at hi
  | cons hab ht ih =>
    cases i with
    | zero => exact .cons (h _ rfl) ht
    | succ i => exact .cons hab (ih (Nat.lt_of_succ_lt_succ hi) h)

end Pico
