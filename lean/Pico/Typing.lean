import Pico.Subtyping
import Pico.ViewpointAdaptation

namespace Pico
open q method_scope

inductive CollectFields (ct : class_table) : class_name → List field_def → Prop
  | missing {c} : find_class ct c = none → CollectFields ct c []
  | root {c d} : find_class ct c = some d → d.signature.super = none → CollectFields ct c []
  | inheritFields {c d p fs} : find_class ct c = some d → d.signature.super = some p →
      CollectFields ct p fs → CollectFields ct c (fs ++ d.body.fields)

inductive FieldLookup (ct : class_table) (c : class_name) (f : Var) (d : field_def) : Prop
  | found {fs} : CollectFields ct c fs → gget fs f = some d → FieldLookup ct c f d

abbrev sf_def_rel := FieldLookup
def sf_assignability_rel (ct : class_table) (c : class_name) (f : Var) (x : a) :=
  ∃ d, FieldLookup ct c f d ∧ d.ftype.assignability = x
def sf_mutability_rel (ct : class_table) (c : class_name) (f : Var) (x : q_f) :=
  ∃ d, FieldLookup ct c f d ∧ d.ftype.mutability = x

section
variable {ct : class_table} {c p : class_name} {f : Var} {d : class_def}

theorem collect_fields_deterministic_rel {xs ys} (h : CollectFields ct c xs)
    (k : CollectFields ct c ys) : xs = ys := by
  induction h generalizing ys <;> cases k <;> grind

theorem field_lookup_deterministic_rel {x y} (h : FieldLookup ct c f x)
    (k : FieldLookup ct c f y) : x = y := by
  obtain ⟨hx, ex⟩ := h
  obtain ⟨hy, ey⟩ := k
  cases collect_fields_deterministic_rel hx hy
  exact Option.some.inj (ex.symm.trans ey)

theorem field_inheritance_preserves_type {x} (h : find_class ct c = some d)
    (s : d.signature.super = some p) (k : FieldLookup ct p f x) : FieldLookup ct c f x := by
  obtain ⟨cf, e⟩ := k
  exact .found (.inheritFields h s cf) ((List.getElem?_append_left (gget_dom e)).trans e)

theorem field_inheritance_subtyping {x} (sub : base_subtype ct c p)
    (k : FieldLookup ct p f x) : FieldLookup ct c f x := by
  induction sub with
  | refl => exact k
  | trans _ _ ih jk => exact ih (jk k)
  | parent hc _ hs =>
    obtain ⟨dc, e⟩ := find_class_Some hc
    simp [parent_lookup, e] at hs
    exact field_inheritance_preserves_type e hs k

theorem sf_def_subtyping {x} (sub : base_subtype ct c p) (k : sf_def_rel ct p f x) :
    sf_def_rel ct c f x := field_inheritance_subtyping sub k

theorem sf_assignability_subtyping {x} (sub : base_subtype ct c p)
    (k : sf_assignability_rel ct p f x) : sf_assignability_rel ct c f x := by
  obtain ⟨fd, l, e⟩ := k
  exact ⟨fd, field_inheritance_subtyping sub l, e⟩

theorem sf_assignability_deterministic_rel {x y} (h : sf_assignability_rel ct c f x)
    (k : sf_assignability_rel ct c f y) : x = y := by
  obtain ⟨_, hx, rfl⟩ := h
  obtain ⟨_, hy, rfl⟩ := k
  rw [field_lookup_deterministic_rel hx hy]

def constructor_def_lookup (ct : class_table) (c : class_name) :=
  (find_class ct c).map (·.body.constructor)

def constructor_sig_lookup (ct : class_table) (c : class_name) :=
  (constructor_def_lookup ct c).map (·.csignature)

theorem constructor_def_lookup_dom {x} (h : constructor_def_lookup ct c = some x) :
    c < ct.length := by
  obtain ⟨_, e, _⟩ := Option.map_eq_some_iff.mp h
  exact find_class_dom e

theorem constructor_sig_lookup_implies_def {x} (h : constructor_sig_lookup ct c = some x) :
    ∃ y, constructor_def_lookup ct c = some y ∧ y.csignature = x :=
  Option.map_eq_some_iff.mp h

theorem constructor_sig_lookup_dom {x} (h : constructor_sig_lookup ct c = some x) :
    c < ct.length := by
  obtain ⟨_, e, _⟩ := constructor_sig_lookup_implies_def h
  exact constructor_def_lookup_dom e

def eq_method_name (m n : method_name) := m == n
def gget_method (ms : List method_def) (m : method_name) :=
  ms.find? fun md => eq_method_name md.msignature.mname m

def override (ps own : List method_def) :=
  own ++ ps.filter fun pm => !(own.any fun om =>
    eq_method_name pm.msignature.mname om.msignature.mname)

end
inductive CollectMethods (ct : class_table) : class_name → List method_def → Prop
  | missing {c} : find_class ct c = none → CollectMethods ct c []
  | root {c d} : find_class ct c = some d → d.signature.super = none →
      c < ct.length → CollectMethods ct c d.body.methods
  | inherited {c d p ms} : find_class ct c = some d → d.signature.super = some p →
      c < ct.length → p < ct.length → d.signature.cname > p → CollectMethods ct p ms →
      CollectMethods ct c (override ms d.body.methods)

def wf_stypeuse (ct : class_table) (u : q) (c : class_name) : Prop :=
  match bound ct c with
  | some b => vpa_mutability_bound u b ⊑ₚ u ∧ c < ct.length
  | none => False

def wf_field (ct : class_table) (fd : field_def) :=
  wf_stypeuse ct (qf2q fd.ftype.mutability) fd.ftype.f_base_type

def wf_senv (ct : class_table) (s : s_env) :=
  0 < s.length ∧ Forall (fun t => wf_stypeuse ct t.sqtype t.sctype) s

theorem senv_var_domain {ct : class_table} {s i t} (h : wf_senv ct s) (e : static_getType s i = some t) :
    t.sctype < ct.length := by
  have ht := Forall_nth_error h.2 e
  unfold wf_stypeuse at ht
  split at ht
  · exact ht.2
  · contradiction

inductive FindMethodWithName (ct : class_table) : class_name → method_name → method_def → Prop
  | here {c d m md} : find_class ct c = some d → gget_method d.body.methods m = some md →
      FindMethodWithName ct c m md
  | parent {c d m md p} : find_class ct c = some d → gget_method d.body.methods m = none →
      d.signature.super = some p → FindMethodWithName ct p m md → FindMethodWithName ct c m md

section
variable {ct : class_table} {c p : class_name} {d : class_def}
variable {m : method_name} {md : method_def}

theorem gget_method_name_consistent {ms} (h : gget_method ms m = some md) :
    md.msignature.mname = m := by
  simpa [eq_method_name] using List.find?_some h

theorem find_method_with_name_consistent (h : FindMethodWithName ct c m md) :
    md.msignature.mname = m := by
  induction h with
  | here _ e => exact gget_method_name_consistent e
  | parent _ _ _ _ ih => exact ih

theorem find_method_with_name_deterministic {x y} (h : FindMethodWithName ct c m x)
    (k : FindMethodWithName ct c m y) : x = y := by
  induction h generalizing y <;> cases k <;> grind

end

def fieldView (mt : method_scope) (u : q) (fd : field_def) : qualified_type :=
  let adapt := match mt with
    | AbstractState | ConcreteState => vpa_mutability_stype_fld_abstract_state
    | ReadonlyState | TransitiveState => vpa_mutability_stype_fld_readonly_state
  ⟨adapt u fd.ftype.mutability, fd.ftype.f_base_type⟩

inductive expr_has_type (ct : class_table) (s : s_env) (mt : method_scope) :
    expr → qualified_type → Prop
  | null {u c} : wf_senv ct s → c < ct.length → expr_has_type ct s mt .ENull ⟨u, c⟩
  | var {x t} : wf_senv ct s → static_getType s x = some t → expr_has_type ct s mt (.EVar x) t
  | field {x t f fd} : wf_senv ct s → static_getType s x = some t →
      sf_def_rel ct t.sctype f fd →
      expr_has_type ct s mt (.EField x f) (fieldView mt t.sqtype fd)

def vpa_mutability_constructor_param (b : q_c) (t : qualified_type) : qualified_type :=
  ⟨vpa_mutability_qq_abstract_state (qc2q b) t.sqtype, t.sctype⟩

abbrev vpa_mutability_override := vpa_mutability_constructor_param

def method_override_compatible (ct : class_table) (b : q_c) (x y : method_sig) :=
  x.mname = y.mname ∧ x.mscope = y.mscope ∧
  qualified_type_subtype ct x.mret (vpa_mutability_override b y.mret) ∧
  Forall2 (fun u v => qualified_type_subtype ct (vpa_mutability_override b u) v)
    y.mparams x.mparams ∧
  (vpa_mutability_override b y.mreceiver).sqtype ⊑ₚ x.mreceiver.sqtype

inductive method_signature_refinement (ct : class_table) : method_sig → method_sig → Prop
  | refl {x} : method_signature_refinement ct x x
  | step {b} {x y : method_sig} : bound ct x.mreceiver.sctype = some b →
      base_subtype ct x.mreceiver.sctype y.mreceiver.sctype →
      wf_senv ct (x.mreceiver :: x.mparams) → method_override_compatible ct b x y →
      method_signature_refinement ct x y
  | trans {x y z} : method_signature_refinement ct x y → method_signature_refinement ct y z →
      method_signature_refinement ct x z

def is_nonmutable_qualifier (u : q) := u = RO ∨ u = Lost ∨ u = RDM ∨ u = Imm

def signature_has_no_mutable_roots (ms : method_sig) :=
  is_nonmutable_qualifier ms.mreceiver.sqtype ∧ Forall (fun t => is_nonmutable_qualifier t.sqtype)
    ms.mparams

abbrev get_this_qualified_type (s : s_env) := s.head?

def slotView (mt : method_scope) :=
  match mt with
  | AbstractState | ReadonlyState => vpa_assignability
  | ConcreteState | TransitiveState => vpa_assignability_cs_ts

def callScope (mt target : method_scope) : Prop :=
  match mt with
  | AbstractState => True
  | ConcreteState => method_scope_subtype target ConcreteState
  | ReadonlyState | TransitiveState =>
    target ≠ AbstractState ∧ target ≠ ConcreteState ∧ method_scope_subtype target mt

def callView (mt : method_scope) :=
  match mt with
  | AbstractState | ConcreteState => vpa_mutability_tt_abstract_state
  | ReadonlyState | TransitiveState => vpa_mutability_tt_readonly_state

inductive stmt_typing (ct : class_table) : s_env → method_scope → stmt → s_env → Prop
  | skip {s mt} : wf_senv ct s → stmt_typing ct s mt .SSkip s
  | decl {s mt x} {t : qualified_type} : wf_senv ct s → wf_stypeuse ct t.sqtype t.sctype →
      static_getType s x = none → static_getType (s ++ [t]) x = some t →
      stmt_typing ct s mt (.SLocal t x) (s ++ [t])
  | assign {s mt x e te tr tx} : wf_senv ct s → expr_has_type ct s mt e te →
      get_this_qualified_type s = some tr → x ≠ 0 → static_getType s x = some tx →
      qualified_type_subtype ct te tx → stmt_typing ct s mt (.SVarAss x e) s
  | write {s mt x f y tx ty tr fd a₁} : wf_senv ct s → static_getType s x = some tx →
      static_getType s y = some ty → get_this_qualified_type s = some tr →
      sf_def_rel ct tx.sctype f fd → sf_assignability_rel ct tx.sctype f a₁ →
      qualified_type_subtype ct ty (fieldView mt tx.sqtype fd) →
      slotView mt tx.sqtype a₁ = .Assignable → stmt_typing ct s mt (.SFldWrite x f y) s
  | new {s mt x tx b c args ts tr cs} : wf_senv ct s → static_getType s x = some tx →
      static_getType_list s args = some ts → get_this_qualified_type s = some tr →
      constructor_sig_lookup ct c = some cs → x ≠ 0 →
      vpa_mutability_bound (qc2q b) cs.cqualifier = qc2q b →
      Forall2 (qualified_type_subtype ct) ts (cs.cparams.map (vpa_mutability_constructor_param b)) →
      qualified_type_subtype ct ⟨qc2q b, c⟩ tx → stmt_typing ct s mt (.SNew x b c args) s
  | call {s mt x m y args ts tr tx ty md} : wf_senv ct s → static_getType s x = some tx →
      static_getType s y = some ty → static_getType_list s args = some ts →
      get_this_qualified_type s = some tr → FindMethodWithName ct ty.sctype m md → x ≠ 0 →
      qualified_type_subtype ct (callView mt ty md.msignature.mret) tx →
      (qualified_type_subtype ct ty (callView mt ty md.msignature.mreceiver) ∨
        (ty.sqtype = RO ∧ md.msignature.mreceiver.sqtype = RDM ∧
          base_subtype ct ty.sctype md.msignature.mreceiver.sctype)) →
      Forall2 (fun arg t => qualified_type_subtype ct arg (callView mt ty t)) ts
        md.msignature.mparams → callScope mt md.msignature.mscope →
      stmt_typing ct s mt (.SCall x m y args) s
  | seq {s mt u v a₁ a₂} : wf_senv ct s → stmt_typing ct s mt a₁ u → stmt_typing ct u mt a₂ v →
      stmt_typing ct s mt (.SSeq a₁ a₂) v

theorem stmt_typing_wf_env {ct s mt st u} (h : stmt_typing ct s mt st u) : wf_senv ct s := by
  cases h <;> assumption

def wf_constructor_object (ct : class_table) (c : class_name) (ctor : constructor_def) :=
  parent_lookup ct c = none ∧ constructor_def_lookup ct c = some ctor ∧
  some ctor.csignature.cqualifier = bound ct c ∧ ctor.csignature.cparams = [] ∧ CollectFields ct c []

def wf_constructor (ct : class_table) (c : class_name) (cs : constructor_sig) :=
  bound ct c = some cs.cqualifier ∧
  Forall (fun t => wf_stypeuse ct t.sqtype t.sctype) cs.cparams ∧
  ∃ fs, CollectFields ct c fs ∧ cs.cparams.length = fs.length ∧
    Forall2 (fun t fd => qualified_type_subtype ct (vpa_mutability_constructor_param cs.cqualifier t)
      ⟨vpa_mutability_constructor_fld cs.cqualifier fd.ftype.mutability, fd.ftype.f_base_type⟩)
      cs.cparams fs

def wf_method (ct : class_table) (c : class_name) (md : method_def) :=
  let ms := md.msignature
  wf_stypeuse ct ms.mret.sqtype ms.mret.sctype ∧
  ∃ s t, stmt_typing ct (ms.mreceiver :: ms.mparams) ms.mscope md.mbody.mbody_stmt s ∧
    md.mbody.mreturn < s.length ∧ static_getType s md.mbody.mreturn = some t ∧
    qualified_type_subtype ct t ms.mret ∧
    (∀ d p inherited b, find_class ct c = some d → d.signature.super = some p →
      bound ct c = some b → FindMethodWithName ct p ms.mname inherited →
      method_override_compatible ct b ms inherited.msignature) ∧
    ms.mreceiver.sctype = c ∧
    (readonly_state_method_scope ms.mscope → signature_has_no_mutable_roots ms)

def uniqueNames (d : class_def) := (d.body.methods.map (·.msignature.mname)).Nodup

inductive wf_class (ct : class_table) (d : class_def) : Prop
  | root : d.signature.super = none → d.signature.class_qualifier = .RDM_c →
      d.body.fields = [] → d.body.methods = [] →
      wf_constructor_object ct d.signature.cname d.body.constructor →
      Forall (wf_field ct) d.body.fields → uniqueNames d → wf_class ct d
  | child {p} : d.signature.super = some p → p < d.signature.cname →
      wf_constructor ct d.signature.cname d.body.constructor.csignature →
      Forall (wf_method ct d.signature.cname) d.body.methods → uniqueNames d →
      (match bound ct p with
       | some b => ∃ fs, CollectFields ct d.signature.cname fs ∧
           (d.signature.class_qualifier = b ∨ b = .RDM_c) ∧ Forall (wf_field ct) fs
       | none => CollectFields ct d.signature.cname []) → wf_class ct d

def wf_class_table (ct : class_table) :=
  Forall (wf_class ct) ct ∧ (∃ d, find_class ct 0 = some d ∧ d.signature.super = none) ∧
  (∀ i d, i > 0 → find_class ct i = some d → d.signature.super ≠ none) ∧
  (∀ i d, find_class ct i = some d → d.signature.cname = i)


variable {ct : class_table} {c p : class_name} {d : class_def} {m : method_name} {md : method_def}

theorem wf_method_receiver_class (h : wf_method ct c md) : md.msignature.mreceiver.sctype = c := by
  obtain ⟨_, _, _, _, _, _, _, _, e, _⟩ := h
  exact e

theorem wf_method_readonly_roots (h : wf_method ct c md) :
    readonly_state_method_scope md.msignature.mscope → signature_has_no_mutable_roots md.msignature := by
  obtain ⟨_, _, _, _, _, _, _, _, _, e⟩ := h
  exact e

theorem find_class_cname_consistent (w : wf_class_table ct) (e : find_class ct c = some d) :
    d.signature.cname = c := w.2.2.2 _ _ e

theorem parent_implies_strict_ordering (w : wf_class_table ct) (_ : c < ct.length)
    (e : find_class ct c = some d) (s : d.signature.super = some p) : p < c := by
  rw [← find_class_cname_consistent w e]
  cases Forall_nth_error w.1 e <;> grind

theorem collect_fields_exists (w : wf_class_table ct) (hc : c < ct.length) :
    ∃ fs, CollectFields ct c fs := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
    obtain ⟨dc, e⟩ := find_class_Some hc
    cases s : dc.signature.super with
    | none => exact ⟨_, .root e s⟩
    | some j =>
      have lt := parent_implies_strict_ordering w hc e s
      obtain ⟨_, h⟩ := ih j lt (Nat.lt_trans lt hc)
      exact ⟨_, .inheritFields e s h⟩

theorem find_overriding_method_deterministic {x y} (_ : wf_class_table ct) (_ : c < ct.length)
    (h : FindMethodWithName ct c m x) (k : FindMethodWithName ct c m y) : x = y :=
  find_method_with_name_deterministic h k

theorem method_lookup_wf_class (w : wf_class_table ct) (_ : c < ct.length)
    (e : find_class ct c = some d) (h : md ∈ d.body.methods) : wf_method ct c md := by
  rw [← find_class_cname_consistent w e]
  cases Forall_nth_error w.1 e with
  | root _ _ _ empty => simp [empty] at h
  | child _ _ _ methods => exact methods md h

theorem method_lookup_in_wellformed_inherited (w : wf_class_table ct) (hc : c < ct.length)
    (h : FindMethodWithName ct c m md) :
    ∃ j dj, base_subtype ct c j ∧ find_class ct j = some dj ∧ md ∈ dj.body.methods ∧
      wf_method ct j md := by
  induction h with
  | here e get =>
    have mem := List.mem_of_find?_eq_some get
    exact ⟨_, _, .refl hc, e, mem, method_lookup_wf_class w hc e mem⟩
  | parent e _ s _ ih =>
    have hp := Nat.lt_trans (parent_implies_strict_ordering w hc e s) hc
    obtain ⟨j, dj, sub, rest⟩ := ih hp
    exact ⟨j, dj, .trans (.parent hc hp (by simp [parent_lookup, e, s])) sub, rest⟩

theorem method_inheritance_exists (_ : wf_class_table ct) (sub : base_subtype ct c p)
    (h : FindMethodWithName ct p m md) : ∃ x, FindMethodWithName ct c m x := by
  induction sub generalizing md with
  | refl => exact ⟨_, h⟩
  | trans _ _ ih jk =>
    obtain ⟨_, mid⟩ := jk h
    exact ih mid
  | parent hc _ hs =>
    obtain ⟨dc, e⟩ := find_class_Some hc
    simp [parent_lookup, e] at hs
    cases get : gget_method dc.body.methods m with
    | none => exact ⟨_, .parent e get hs h⟩
    | some _ => exact ⟨_, .here e get⟩

theorem method_signature_refines_subtype {x y} (w : wf_class_table ct)
    (sub : base_subtype ct c p) (h : FindMethodWithName ct c m x) (k : FindMethodWithName ct p m y) :
    method_signature_refinement ct x.msignature y.msignature := by
  induction sub generalizing x y with
  | refl => cases find_method_with_name_deterministic h k; exact .refl
  | trans _ right ih jk =>
    obtain ⟨_, mid⟩ := method_inheritance_exists w right k
    exact .trans (ih h mid) (jk mid k)
  | @parent i j hi hj hs =>
    cases h with
    | parent e _ s prior =>
      simp [parent_lookup, e, s] at hs
      subst j
      cases find_method_with_name_deterministic prior k
      exact .refl
    | @here _ dc _ _ e get =>
      have s : dc.signature.super = some j := by simpa [parent_lookup, e] using hs
      have wf := method_lookup_wf_class w hi e (List.mem_of_find?_eq_some get)
      have rx := wf_method_receiver_class wf
      obtain ⟨_, _, _, body, _, _, _, compat, _⟩ := wf
      obtain ⟨_, _, sub, _, _, wy⟩ := method_lookup_in_wellformed_inherited w hj k
      have ry := wf_method_receiver_class wy
      have b : bound ct i = some dc.signature.class_qualifier := by simp [bound, e]
      refine .step (rx.symm ▸ b : bound ct x.msignature.mreceiver.sctype = _) ?_
        (stmt_typing_wf_env body) (compat dc j y _ e s b ?_)
      · rw [rx, ry]
        exact .trans (.parent hi hj hs) sub
      · rw [gget_method_name_consistent get]
        exact k


variable {x y : method_sig} {b : q_c} {u v : q} {t r : qualified_type} {i : Nat}

theorem method_signature_refinement_scope_eq (h : method_signature_refinement ct x y) :
    x.mscope = y.mscope := by
  induction h with
  | refl => rfl
  | step _ _ _ ok => exact ok.2.1
  | trans _ _ ih jk => exact ih.trans jk

theorem Forall2.length_eq {A B : Type} {P : A → B → Prop} {xs ys} (h : Forall2 P xs ys) :
    xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem method_signature_refinement_params_length (h : method_signature_refinement ct x y) :
    x.mparams.length = y.mparams.length := by
  induction h with
  | refl => rfl
  | step _ _ _ ok => exact ok.2.2.2.1.length_eq.symm
  | trans _ _ ih jk => exact ih.trans jk

def is_mut_or_ro (u : q) := u = Mut ∨ u = RO
def is_rdm_or_bot (u : q) := u = RDM ∨ u = Bot
def is_concrete_or_rdm_or_bot (u : q) := u = Mut ∨ u = Imm ∨ u = RDM ∨ u = Bot
def is_mut_or_bot (u : q) := u = Mut ∨ u = Bot
def is_imm_or_bot (u : q) := u = Imm ∨ u = Bot

abbrev adaptQ (b : q_c) (u : q) := vpa_mutability_qq_abstract_state (qc2q b) u

theorem method_signature_refinement_ro_receiver (h : method_signature_refinement ct x y)
    (e : y.mreceiver.sqtype = RO) : x.mreceiver.sqtype = RO := by
  induction h with
  | refl => exact e
  | @step b x y _ _ _ ok =>
    have s : adaptQ b y.mreceiver.sqtype ⊑ₚ x.mreceiver.sqtype := ok.2.2.2.2
    rw [e] at s
    change RO ⊑ₚ _ at s
    generalize x.mreceiver.sqtype = z at *
    cases s <;> rfl
  | trans _ _ ih jk => exact ih (jk e)

theorem method_signature_refinement_mut_receiver (h : method_signature_refinement ct x y)
    (e : y.mreceiver.sqtype = Mut) : is_mut_or_ro x.mreceiver.sqtype := by
  induction h with
  | refl => exact .inl e
  | @step b x y _ _ _ ok =>
    have s : adaptQ b y.mreceiver.sqtype ⊑ₚ x.mreceiver.sqtype := ok.2.2.2.2
    rw [e] at s
    change Mut ⊑ₚ _ at s
    generalize x.mreceiver.sqtype = z at *
    cases s <;> simp [is_mut_or_ro]
  | trans left _ ih jk =>
    rcases jk e with hm | ro
    · exact ih hm
    · exact .inr (method_signature_refinement_ro_receiver left ro)

theorem override_qualifier_rdm_or_bot_backwards (s : adaptQ b u ⊑ₚ v)
    (h : is_rdm_or_bot v) : is_rdm_or_bot u := by
  cases u <;> cases b <;> simp [adaptQ, qc2q, vpa_mutability_qq_abstract_state,
    is_rdm_or_bot] at * <;> cases s <;> simp_all

theorem override_parameter_rdm_or_bot_backwards
    (s : qualified_type_subtype ct (vpa_mutability_override b t) r)
    (h : is_rdm_or_bot r.sqtype) : is_rdm_or_bot t.sqtype :=
  override_qualifier_rdm_or_bot_backwards (b := b) (qualified_type_subtype_q_subtype s) h

theorem adapt_bot_backwards (s : adaptQ b u ⊑ₚ v) (h : v = Bot) : u = Bot := by
  subst v
  cases u <;> cases b <;> simp [adaptQ, qc2q, vpa_mutability_qq_abstract_state] at * <;> cases s

theorem override_parameter_bot_backwards
    (s : qualified_type_subtype ct (vpa_mutability_override b t) r) (h : r.sqtype = Bot) :
    t.sqtype = Bot := adapt_bot_backwards (b := b) (qualified_type_subtype_q_subtype s) h

theorem method_signature_refinement_receiver_rdm_or_bot (h : method_signature_refinement ct x y)
    (e : is_rdm_or_bot x.mreceiver.sqtype) : is_rdm_or_bot y.mreceiver.sqtype := by
  induction h with
  | refl => exact e
  | @step b _ _ _ _ _ ok => exact override_qualifier_rdm_or_bot_backwards (b := b) ok.2.2.2.2 e
  | trans _ _ ih jk => exact jk (ih e)

theorem parameter_backwards (P : q → Prop)
    (step : ∀ {b u v}, adaptQ b u ⊑ₚ v → P v → P u)
    (h : method_signature_refinement ct x y)
    (hx : x.mparams[i]? = some t) (hy : y.mparams[i]? = some r) (e : P t.sqtype) : P r.sqtype := by
  induction h generalizing t r with
  | refl => cases Option.some.inj (hx.symm.trans hy); exact e
  | @step b _ _ _ _ _ ok =>
    have sub := Forall2_nth_error ok.2.2.2.1 hy hx
    exact step (b := b) (qualified_type_subtype_q_subtype sub) e
  | trans left _ ih jk =>
    obtain ⟨_, mid⟩ := gget_Some ((method_signature_refinement_params_length left) ▸ gget_dom hx :
      i < _)
    exact jk mid hy (ih hx mid e)

theorem method_signature_refinement_parameter_rdm_or_bot (h : method_signature_refinement ct x y)
    (hx : x.mparams[i]? = some t) (hy : y.mparams[i]? = some r) :
    is_rdm_or_bot t.sqtype → is_rdm_or_bot r.sqtype :=
  parameter_backwards is_rdm_or_bot override_qualifier_rdm_or_bot_backwards h hx hy

theorem method_signature_refinement_parameter_bot_backwards (h : method_signature_refinement ct x y)
    (hx : x.mparams[i]? = some t) (hy : y.mparams[i]? = some r) :
    t.sqtype = Bot → r.sqtype = Bot :=
  parameter_backwards (· = Bot) adapt_bot_backwards h hx hy


theorem override_return_concrete_or_rdm_or_bot (s : u ⊑ₚ adaptQ b v)
    (h : is_concrete_or_rdm_or_bot v) : is_concrete_or_rdm_or_bot u := by
  cases v <;> cases b <;>
    simp [is_concrete_or_rdm_or_bot, adaptQ, qc2q, vpa_mutability_qq_abstract_state] at * <;>
    cases s <;> simp

theorem return_forward (P : q → Prop)
    (step : ∀ {b u v}, u ⊑ₚ adaptQ b v → P v → P u)
    (h : method_signature_refinement ct x y) (e : P y.mret.sqtype) : P x.mret.sqtype := by
  induction h with
  | refl => exact e
  | @step b _ _ _ _ _ ok => exact step (b := b) (qualified_type_subtype_q_subtype ok.2.2.1) e
  | trans _ _ ih jk => exact ih (jk e)

theorem method_signature_refinement_return_concrete_or_rdm_or_bot
    (h : method_signature_refinement ct x y) :
    is_concrete_or_rdm_or_bot y.mret.sqtype → is_concrete_or_rdm_or_bot x.mret.sqtype :=
  return_forward _ override_return_concrete_or_rdm_or_bot h

theorem override_return_bot (s : u ⊑ₚ adaptQ b Bot) : u = Bot := by
  change u ⊑ₚ Bot at s
  cases s <;> rfl

theorem method_signature_refinement_return_bot (h : method_signature_refinement ct x y) :
    y.mret.sqtype = Bot → x.mret.sqtype = Bot := by
  apply return_forward (· = Bot) _ h
  rintro b u v s rfl
  exact override_return_bot s

theorem override_return_mut_or_bot (s : u ⊑ₚ adaptQ b Mut) : is_mut_or_bot u := by
  change u ⊑ₚ Mut at s
  cases s <;> simp [is_mut_or_bot]

theorem method_signature_refinement_return_mut_or_bot (h : method_signature_refinement ct x y)
    (e : y.mret.sqtype = Mut) : is_mut_or_bot x.mret.sqtype := by
  refine return_forward is_mut_or_bot ?_ h (.inl e)
  rintro b u v s (rfl | rfl)
  · exact override_return_mut_or_bot s
  · exact .inr (override_return_bot s)

theorem method_signature_refinement_return_imm_or_bot (h : method_signature_refinement ct x y)
    (e : y.mret.sqtype = Imm) : is_imm_or_bot x.mret.sqtype := by
  refine return_forward is_imm_or_bot ?_ h (.inl e)
  rintro b u v s (rfl | rfl)
  · change u ⊑ₚ Imm at s
    cases s <;> simp [is_imm_or_bot]
  · exact .inr (override_return_bot s)

theorem subtype_mut_or_bot (s : qualified_type_subtype ct t r) (e : r.sqtype = Mut) :
    is_mut_or_bot t.sqtype := by
  have h := qualified_type_subtype_q_subtype s
  rw [e] at h
  exact override_return_mut_or_bot (b := .Mut_c) h

theorem subtype_concrete_or_rdm_or_bot (s : qualified_type_subtype ct t r)
    (e : is_concrete_or_rdm_or_bot r.sqtype) : is_concrete_or_rdm_or_bot t.sqtype := by
  have h := qualified_type_subtype_q_subtype s
  generalize t.sqtype = a₁ at *
  generalize r.sqtype = a₂ at *
  cases h <;> simp_all [is_concrete_or_rdm_or_bot]

theorem method_signature_refinement_receiver_base (h : method_signature_refinement ct x y)
    (hc : x.mreceiver.sctype < ct.length) : base_subtype ct x.mreceiver.sctype y.mreceiver.sctype := by
  induction h with
  | refl => exact .refl hc
  | step _ sub => exact sub
  | trans _ _ ih jk => exact .trans (ih hc) (jk (base_subtype_domain (ih hc)).2)

theorem rdm_step (s : u ⊑ₚ adaptQ b RDM) : u = qc2q b ∨ u = Bot := by
  cases b <;> simp [adaptQ, qc2q, vpa_mutability_qq_abstract_state] at * <;> cases s <;> simp

theorem override_rdm_return_to_mut_rdm_parameter_requires_parent_bot {cr pr : qualified_type}
    (ret : qualified_type_subtype ct cr (vpa_mutability_override b pr))
    (hp : pr.sqtype = RDM) (hc : cr.sqtype = Mut)
    (par : qualified_type_subtype ct (vpa_mutability_override b r) t)
    (ht : t.sqtype = RDM) : r.sqtype = Bot := by
  have s : cr.sqtype ⊑ₚ adaptQ b pr.sqtype := qualified_type_subtype_q_subtype ret
  rw [hc, hp] at s
  have k : adaptQ b r.sqtype ⊑ₚ t.sqtype := qualified_type_subtype_q_subtype par
  rw [ht] at k
  rcases override_parameter_rdm_or_bot_backwards par (.inl ht) with e | e
  · rw [e] at k
    have := rdm_step s
    cases b <;> simp [qc2q] at this
    change Mut ⊑ₚ RDM at k
    cases k
  · exact e


theorem method_signature_refinement_mut_return_rdm_parameter_parent_bot
    (h : method_signature_refinement ct x y) (ep : y.mret.sqtype = RDM) (ec : x.mret.sqtype = Mut)
    (hx : x.mparams[i]? = some t) (hy : y.mparams[i]? = some r) (e : t.sqtype = RDM) :
    r.sqtype = Bot := by
  induction h generalizing t r with
  | refl => grind
  | step _ _ _ ok =>
    have par := Forall2_nth_error ok.2.2.2.1 hy hx
    exact override_rdm_return_to_mut_rdm_parameter_requires_parent_bot ok.2.2.1 ep ec par e
  | @trans x z y left right ih jk =>
    have hi := gget_dom hx
    rw [method_signature_refinement_params_length left] at hi
    obtain ⟨a₁, mid⟩ := gget_Some hi
    have back := method_signature_refinement_parameter_bot_backwards right mid hy
    rcases method_signature_refinement_parameter_rdm_or_bot left hx mid (.inl e) with hr | hb
    · rcases method_signature_refinement_return_concrete_or_rdm_or_bot right
        (.inr (.inr (.inl ep))) with hm | him | hd | hb
      · exact jk ep hm mid hy hr
      · have := method_signature_refinement_return_imm_or_bot left him
        grind [is_imm_or_bot]
      · exact back (ih hd ec hx mid e)
      · have := method_signature_refinement_return_bot left hb
        grind
    · exact back hb

theorem rdm_receiver_step (s : adaptQ b u ⊑ₚ v) (e : u = RDM ∨ u = RO) :
    v = qc2q b ∨ v = RO := by
  rcases e with rfl | rfl <;> cases b <;>
    simp [adaptQ, qc2q, vpa_mutability_qq_abstract_state] at * <;> cases s <;> simp

theorem method_signature_refinement_from_rdm_receiver_shape
    (h : method_signature_refinement ct x y) (ep : y.mret.sqtype = RDM)
    (er : y.mreceiver.sqtype = RDM ∨ y.mreceiver.sqtype = RO) :
    (x.mret.sqtype = Mut → is_mut_or_ro x.mreceiver.sqtype) ∧
    (x.mret.sqtype = RDM → x.mreceiver.sqtype = RDM ∨ x.mreceiver.sqtype = RO) := by
  induction h with
  | refl => grind
  | @step b x y _ _ _ ok =>
    have s : x.mret.sqtype ⊑ₚ adaptQ b y.mret.sqtype := qualified_type_subtype_q_subtype ok.2.2.1
    rw [ep] at s
    have := rdm_step s
    have := rdm_receiver_step (b := b) ok.2.2.2.2 er
    grind [is_mut_or_ro]
  | trans left right ih jk =>
    rcases method_signature_refinement_return_concrete_or_rdm_or_bot right
        (.inr (.inr (.inl ep))) with hm | him | hd | hb
    · have ret := method_signature_refinement_return_mut_or_bot left hm
      rcases (jk ep er).1 hm with hmut | hro
      · have := method_signature_refinement_mut_receiver left hmut
        grind [is_mut_or_bot]
      · have := method_signature_refinement_ro_receiver left hro
        grind [is_mut_or_bot, is_mut_or_ro]
    · have := method_signature_refinement_return_imm_or_bot left him
      grind [is_imm_or_bot]
    · exact ih hd ((jk ep er).2 hd)
    · have := method_signature_refinement_return_bot left hb
      grind

theorem method_signature_refinement_mut_from_rdm_has_ro_receiver
    (h : method_signature_refinement ct x y) (roots : signature_has_no_mutable_roots x)
    (ep : y.mret.sqtype = RDM) (er : y.mreceiver.sqtype = RDM ∨ y.mreceiver.sqtype = RO)
    (ec : x.mret.sqtype = Mut) : x.mreceiver.sqtype = RO := by
  have := (method_signature_refinement_from_rdm_receiver_shape h ep er).1 ec
  have := roots.1
  grind [is_mut_or_ro, is_nonmutable_qualifier]

end Pico
