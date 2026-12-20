import Pico.Reachability

namespace Pico
open value q q_r a

def get_this_var_mapping : var_mapping → Option Loc
  | Iot i :: _ => some i
  | _ => none

theorem get_this_var_mapping_app_null_last (vs : var_mapping) :
    get_this_var_mapping (vs ++ [Null_a]) = get_this_var_mapping vs := by
  cases vs with
  | nil => rfl
  | cons v _ => cases v <;> rfl

theorem get_this_var_mapping_update_vars_app_null (r : r_env) :
    get_this_var_mapping (set_vars r (r.vars ++ [Null_a])).vars = get_this_var_mapping r.vars :=
  get_this_var_mapping_app_null_last _

def r_muttype (h : heap) (i : Loc) := (runtime_getObj h i).map (·.rt_type.rqtype)
def r_basetype (h : heap) (i : Loc) := (runtime_getObj h i).map (·.rt_type.rctype)
def r_type (h : heap) (i : Loc) := (runtime_getObj h i).map Obj.rt_type

def update_field (h : heap) (i : Loc) (f : Var) (v : value) :=
  match runtime_getObj h i with
  | none => h
  | some o => update i (set_fields_map o (update f v o.fields_map)) h

theorem update_field_length (h : heap) (i f : Nat) (v : value) :
    (update_field h i f v).length = h.length := by
  unfold update_field
  split <;> simp [update]

def vpa_mutability_runtime_bound_agree : q_r → q_c → Bool
  | _, .RDM_c | Mut_r, .Mut_c | Imm_r, .Imm_c => true
  | _, _ => false

def wf_rtypeuse (ct : class_table) (u : q_r) (c : class_name) :=
  ∃ b, bound ct c = some b ∧ c < ct.length ∧ vpa_mutability_runtime_bound_agree u b = true

def qualifier_typable_heap : q_r → q → Prop
  | Imm_r, Imm | Mut_r, Mut | _, RO => True
  | _, _ => False

def qualifier_typable_context (u : q_r) (v : q) (ctx : q_r) :=
  qualifier_typable_heap u (vpa_mutability_runtime ctx v) ∨ vpa_mutability_runtime ctx v = Lost

def fieldTyped (ct : class_table) (h : heap) (u : q_r) (v : value) (fd : field_def) : Prop :=
  match v with
  | Null_a => True
  | Iot i => ∃ rt, r_type h i = some rt ∧ base_subtype ct rt.rctype fd.ftype.f_base_type ∧
      qualifier_typable_heap rt.rqtype (vpa_mutability_rec_fld u fd.ftype.mutability)

def wf_obj (ct : class_table) (h : heap) (i : Loc) :=
  ∃ o, runtime_getObj h i = some o ∧ wf_rtypeuse ct o.rt_type.rqtype o.rt_type.rctype ∧
    ∃ fs, CollectFields ct o.rt_type.rctype fs ∧ o.fields_map.length = fs.length ∧
      Forall2 (fieldTyped ct h o.rt_type.rqtype) o.fields_map fs

def validValue (h : heap) : value → Prop
  | Null_a => True
  | Iot i => (runtime_getObj h i).isSome

def wf_renv (_ : class_table) (r : r_env) (h : heap) :=
  r.vars.length > 0 ∧ (∃ i, get_this_var_mapping r.vars = some i ∧ i < h.length) ∧
    Forall (validValue h) r.vars

def wf_heap (ct : class_table) (h : heap) := ∀ i, i < h.length → wf_obj ct h i

def wf_r_typable (ct : class_table) (h : heap) (i : Loc) (t : qualified_type) (ctx : q_r) :=
  ∃ rt, r_type h i = some rt ∧ base_subtype ct rt.rctype t.sctype ∧
    qualifier_typable_context rt.rqtype t.sqtype ctx

def valueTyped (ct : class_table) (h : heap) (ctx : q_r) (v : value) (t : qualified_type) : Prop :=
  match v with
  | Null_a => True
  | Iot i => wf_r_typable ct h i t ctx

def wf_r_config (ct : class_table) (s : s_env) (r : r_env) (h : heap) :=
  wf_class_table ct ∧ wf_heap ct h ∧ wf_renv ct r h ∧ wf_senv ct s ∧ s.length = r.vars.length ∧
    ∀ i ctx, get_this_var_mapping r.vars = some i → r_muttype h i = some ctx →
    ∀ j, j < s.length → ∀ t, static_getType s j = some t →
    ∃ v, runtime_getVal r j = some v ∧ valueTyped ct h ctx v t

inductive eval_result where
  | OK | MUTATIONEXP | NPE
  deriving DecidableEq
open eval_result

def runtime_vpa_assignability : q_r → a → a
  | _, Assignable | Mut_r, RDA => Assignable
  | _, _ => Final

def reachable_locations_from_initial_env (h : heap) (r : r_env) (i : Loc) :=
  ∃ x j, runtime_getVal r x = some (Iot j) ∧ reachable h j i

def find_in_list_dec {A : Type} (P : A → Prop) (dec : DecidablePred P) (xs : List A) :
    Sum {x // x ∈ xs ∧ P x} (PLift (∀ x ∈ xs, ¬ P x)) := by
  match xs with
  | [] => exact .inr ⟨by simp⟩
  | x :: tail =>
    letI := dec
    if e : P x then exact .inl ⟨x, by simp, e⟩
    else
      match find_in_list_dec P dec tail with
      | .inl k => exact .inl ⟨k.val, List.mem_cons_of_mem _ k.property.1, k.property.2⟩
      | .inr ne => exact .inr ⟨by simpa [e] using ne.down⟩

inductive eval_expr (ct : class_table) (r : r_env) (h : heap) :
    expr → value → eval_result → r_env → heap → Prop
  | null : eval_expr ct r h .ENull Null_a OK r h
  | var {x v} : runtime_getVal r x = some v → eval_expr ct r h (.EVar x) v OK r h
  | field {x f i o v} : runtime_getVal r x = some (Iot i) → runtime_getObj h i = some o →
      getVal o.fields_map f = some v → eval_expr ct r h (.EField x f) v OK r h
  | npe {x f} : runtime_getVal r x = some Null_a → eval_expr ct r h (.EField x f) Null_a NPE r h

theorem eval_expr_deterministic {ct r h e v a₁ r₁ h₁ w a₂ r₂ h₂}
    (p : eval_expr ct r h e v a₁ r₁ h₁) (q₁ : eval_expr ct r h e w a₂ r₂ h₂) :
    v = w ∧ a₁ = a₂ ∧ r₁ = r₂ ∧ h₁ = h₂ := by
  cases p <;> cases q₁ <;> grind

inductive eval_stmt (ct : class_table) : r_env → heap → stmt → eval_result → r_env → heap → Prop
  | skip {r h} : eval_stmt ct r h .SSkip OK r h
  | decl {r h t x} : runtime_getVal r x = none →
      eval_stmt ct r h (.SLocal t x) OK ⟨r.vars ++ [Null_a]⟩ h
  | assign {r h x e old v} : runtime_getVal r x = some old → eval_expr ct r h e v OK r h →
      eval_stmt ct r h (.SVarAss x e) OK (update_r_env_value r x v) h
  | assignNpe {r h x e old v} : runtime_getVal r x = some old → eval_expr ct r h e v NPE r h →
      eval_stmt ct r h (.SVarAss x e) NPE r h
  | write {r h x f y i o a₁ old v} : runtime_getVal r x = some (Iot i) →
      runtime_getObj h i = some o → getVal o.fields_map f = some old →
      sf_assignability_rel ct o.rt_type.rctype f a₁ → runtime_getVal r y = some v →
      runtime_vpa_assignability o.rt_type.rqtype a₁ = Assignable →
      eval_stmt ct r h (.SFldWrite x f y) OK r (update_field h i f v)
  | writeNpe {r h x f y} : runtime_getVal r x = some Null_a →
      eval_stmt ct r h (.SFldWrite x f y) NPE r h
  | mutation {r h x f y i o a₁ old v} : runtime_getVal r x = some (Iot i) →
      runtime_getObj h i = some o → getVal o.fields_map f = some old →
      sf_assignability_rel ct o.rt_type.rctype f a₁ → runtime_getVal r y = some v →
      runtime_vpa_assignability o.rt_type.rqtype a₁ = Final →
      eval_stmt ct r h (.SFldWrite x f y) MUTATIONEXP r h
  | new {r h x b c ys i u vs} : runtime_getVal r 0 = some (Iot i) →
      runtime_lookup_list r ys = some vs → r_muttype h i = some u →
      eval_stmt ct r h (.SNew x b c ys) OK (update_r_env_value r x (Iot h.length))
        (h ++ [⟨⟨vpa_mutability_object_creation u b, c⟩, vs⟩])
  | call {r h x m y zs i c md vs out h' v} : runtime_getVal r y = some (Iot i) →
      r_basetype h i = some c → FindMethodWithName ct c m md → runtime_lookup_list r zs = some vs →
      eval_stmt ct ⟨Iot i :: vs⟩ h md.mbody.mbody_stmt OK out h' →
      runtime_getVal out md.mbody.mreturn = some v →
      eval_stmt ct r h (.SCall x m y zs) OK (update_r_env_value r x v) h'
  | callNpe {r h x m y zs} : runtime_getVal r y = some Null_a →
      eval_stmt ct r h (.SCall x m y zs) NPE r h
  | callFail {r h x m y zs i c md vs out h' res} : runtime_getVal r y = some (Iot i) →
      r_basetype h i = some c → FindMethodWithName ct c m md → runtime_lookup_list r zs = some vs →
      eval_stmt ct ⟨Iot i :: vs⟩ h md.mbody.mbody_stmt res out h' → res ≠ OK →
      eval_stmt ct r h (.SCall x m y zs) res out h'
  | seq {r h s t mid hm res out h'} : eval_stmt ct r h s OK mid hm →
      eval_stmt ct mid hm t res out h' → eval_stmt ct r h (.SSeq s t) res out h'
  | seqFail {r h s t res out h'} : eval_stmt ct r h s res out h' → res ≠ OK →
      eval_stmt ct r h (.SSeq s t) res out h'

theorem eval_stmt_deterministic {ct r h s a₁ r₁ h₁ a₂ r₂ h₂}
    (p : eval_stmt ct r h s a₁ r₁ h₁) (k : eval_stmt ct r h s a₂ r₂ h₂) :
    a₁ = a₂ ∧ r₁ = r₂ ∧ h₁ = h₂ := by
  induction p generalizing a₂ r₂ h₂ <;> cases k <;>
    grind [eval_expr_deterministic, sf_assignability_deterministic_rel,
      find_method_with_name_deterministic]


variable {ct : class_table} {h h' : heap} {s : s_env} {r r' : r_env} {i j : Loc}
  {t u : qualified_type} {ctx qr : q_r} {args : List Var} {vs : List value}

theorem qualifier_typable_subtype (sub : qualified_type_subtype ct t u)
    (ok : qualifier_typable_context qr t.sqtype ctx) : qualifier_typable_context qr u.sqtype ctx := by
  have qsub := qualified_type_subtype_q_subtype sub
  generalize t.sqtype = x, u.sqtype = y at *
  cases qsub with
  | refl => exact ok
  | rd => cases qr <;> exact .inl trivial
  | bot => cases qr <;> simp [qualifier_typable_context, qualifier_typable_heap,
      vpa_mutability_runtime] at ok

theorem wf_r_typable_subtype (_ : wf_heap ct h) (ok : wf_r_typable ct h i t ctx)
    (sub : qualified_type_subtype ct t u) : wf_r_typable ct h i u ctx := by
  obtain ⟨rt, e, base, qual⟩ := ok
  exact ⟨rt, e, .trans base (qualified_type_subtype_base_subtype sub),
    qualifier_typable_subtype sub qual⟩

theorem get_this_qualified_type_nth_error (e : get_this_qualified_type s = some t) :
    s[0]? = some t := by cases s <;> exact e

theorem get_this_var_mapping_runtime_getVal (e : get_this_var_mapping r.vars = some i) :
    runtime_getVal r 0 = some (Iot i) := by
  change r.vars[0]? = _
  cases h₁ : r.vars with
  | nil => simp [h₁, get_this_var_mapping] at e
  | cons v _ => cases v <;> simp_all [get_this_var_mapping]

theorem vpa_mutability_tt_sctype_abstract_state (x y : qualified_type) :
    (vpa_mutability_tt_abstract_state x y).sctype = y.sctype := rfl

theorem vpa_mutability_tt_sctype_readonly_state (x y : qualified_type) :
    (vpa_mutability_tt_readonly_state x y).sctype = y.sctype := rfl

theorem Forall2_nth_error_prop {A B : Type} {P : A → B → Prop} {xs ys x y}
    (hp : Forall2 P xs ys) (hx : xs[i]? = some x) (hy : ys[i]? = some y) :
    P x y := Forall2_nth_error hp hx hy

theorem nth_error_update_neq {A : Type} (xs : List A) (v : A) (ne : i ≠ j) :
    (update i v xs)[j]? = xs[j]? := update_diff v xs ne

theorem mapM_cons_some {A B : Type} {f : A → Option B} {x xs ys}
    (e : mapM f (x :: xs) = some ys) :
    ∃ y tail, f x = some y ∧ mapM f xs = some tail ∧ ys = y :: tail := by
  unfold mapM at *
  rw [List.mapM_cons] at e
  cases h₁ : f x <;> cases h₂ : List.mapM f xs <;> simp [h₁, h₂] at e ⊢
  exact e.symm

theorem runtime_lookup_list_preserves_length (e : runtime_lookup_list r args = some vs) :
    vs.length = args.length := by
  induction args generalizing vs with
  | nil => simp [runtime_lookup_list, mapM] at e; subst vs; rfl
  | cons _ _ ih =>
    obtain ⟨_, _, _, tail, rfl⟩ := mapM_cons_some e
    exact congrArg Nat.succ (ih tail)

theorem config_get {v} (addr : get_this_var_mapping r.vars = some i)
    (mutability : r_muttype h i = some ctx) (w : wf_r_config ct s r h)
    (st : static_getType s j = some t) (rt : runtime_getVal r j = some v) :
    valueTyped ct h ctx v t := by
  obtain ⟨_, eq, typed⟩ := w.2.2.2.2.2 i ctx addr mutability j (static_getType_dom st) t st
  cases Option.some.inj (eq.symm.trans rt)
  exact typed

theorem runtime_lookup_list_preserves_typing {ts} (addr : get_this_var_mapping r.vars = some i)
    (mu : r_muttype h i = some ctx) (w : wf_r_config ct s r h)
    (st : static_getType_list s args = some ts) (rt : runtime_lookup_list r args = some vs) :
    Forall2 (valueTyped ct h ctx) vs ts := by
  induction args generalizing vs ts with
  | nil =>
    simp [static_getType_list, runtime_lookup_list, mapM] at st rt
    subst ts vs
    exact .nil
  | cons _ _ ih =>
    obtain ⟨_, _, a₁, b₁, rfl⟩ := mapM_cons_some st
    obtain ⟨_, _, a₂, b₂, rfl⟩ := mapM_cons_some rt
    exact .cons (config_get addr mu w a₁ a₂) (ih b₁ b₂)

theorem heap_extension_preserves_objects (o : Obj) (d : i < h.length) :
    runtime_getObj (h ++ [o]) i = runtime_getObj h i := List.getElem?_append_left d

theorem eval_preserves_objects {st res rt} (obj : runtime_getObj h i = some ⟨rt, vs⟩)
    (ev : eval_stmt ct r h st res r' h') : ∃ ws, runtime_getObj h' i = some ⟨rt, ws⟩ := by
  induction ev generalizing vs with
  | @write r h x f y k o a₁ old v _ get _ _ _ _ =>
    unfold update_field
    rw [get]
    by_cases eq : k = i
    · subst k
      cases Option.some.inj (get.symm.trans obj)
      exact ⟨_, runtime_getObj_update_same _ _ _ (runtime_getObj_dom obj)⟩
    · rw [runtime_getObj_update_diff _ _ _ _ eq]
      exact ⟨_, obj⟩
  | new => exact ⟨_, (heap_extension_preserves_objects _ (runtime_getObj_dom obj)).trans obj⟩
  | seq _ _ ih jk =>
    obtain ⟨_, mid⟩ := ih obj
    exact jk mid
  | call _ _ _ _ _ _ ih | callFail _ _ _ _ _ _ ih | seqFail _ _ ih => exact ih obj
  | _ => exact ⟨_, obj⟩

theorem runtime_preserves_r_type_heap {st rt} (obj : runtime_getObj h i = some ⟨rt, vs⟩)
    (ev : eval_stmt ct r h st OK r' h') : ∃ ws, runtime_getObj h' i = some ⟨rt, ws⟩ :=
  eval_preserves_objects obj ev

theorem Forall2_length {A B : Type} {P : A → B → Prop} {xs ys} (p : Forall2 P xs ys) :
    xs.length = ys.length := p.length_eq

theorem runtime_lookup_list_preserves_wf_values (w : wf_renv ct r h)
    (rt : runtime_lookup_list r args = some vs) : Forall (validValue h) vs := by
  induction args generalizing vs with
  | nil => simp [runtime_lookup_list, mapM] at rt; subst vs; simp [Forall]
  | cons _ _ ih =>
    obtain ⟨_, _, get, tail, rfl⟩ := mapM_cons_some rt
    intro x mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact Forall_nth_error w.2.2 get
    · exact ih tail x rest


theorem field_read_qualifier (mt : method_scope) (u : q) (fd : field_def) (qr qv ctx : q_r)
    (recv : qualifier_typable_context qr u ctx)
    (field : qualifier_typable_heap qv (vpa_mutability_rec_fld qr fd.ftype.mutability)) :
    qualifier_typable_context qv (fieldView mt u fd).sqtype ctx := by
  unfold fieldView
  generalize fd.ftype.mutability = f at *
  cases qr <;> cases u <;> cases ctx <;>
    simp [qualifier_typable_context, qualifier_typable_heap, vpa_mutability_runtime] at recv
  all_goals
    cases f <;> cases qv <;>
      simp [qualifier_typable_heap, vpa_mutability_rec_fld, qf2q, vpa_mutability_runtime] at field
  all_goals cases mt <;> first | exact .inl trivial | exact .inr rfl

theorem expr_eval_preservation {mt e v} (addr : get_this_var_mapping r.vars = some i)
    (mu : r_muttype h i = some ctx) (w : wf_r_config ct s r h)
    (ty : expr_has_type ct s mt e t) (ev : eval_expr ct r h e v OK r' h') :
    valueTyped ct h ctx v t := by
  cases ty with
  | null => cases ev; trivial
  | var _ st =>
    cases ev with
    | var get => exact config_get addr mu w st get
  | @field x tx f fd _ st lookup =>
    cases ev with
    | @field _ _ k o _ get obj fld =>
      have recv : wf_r_typable ct h k tx ctx := config_get addr mu w st get
      obtain ⟨rt, he, sub, qual⟩ := recv
      simp [r_type, obj] at he
      subst rt
      obtain ⟨_, eq, _, fs, cf, _, fields⟩ := w.2.1 k (runtime_getObj_dom obj)
      cases Option.some.inj (obj.symm.trans eq)
      obtain ⟨cf', found⟩ := field_inheritance_subtyping sub lookup
      cases collect_fields_deterministic_rel cf cf'
      have typed := Forall2_nth_error fields fld found
      cases v with
      | Null_a => trivial
      | Iot l =>
        obtain ⟨vtype, e, base, val⟩ := typed
        exact ⟨vtype, e, base, field_read_qualifier mt tx.sqtype fd _ _ _ qual val⟩

end Pico
