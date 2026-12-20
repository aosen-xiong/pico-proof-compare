import Pico.AbstractStatePreservation

namespace Pico
open q q_r value eval_result method_scope a
variable {ct : class_table} {h h' : heap} {s s' : s_env} {r r' : r_env} {mt : method_scope}
  {x f y : Var} {st : stmt} {i j : Loc} {c d : class_name} {vs ws us : List value}
  {qr : q_r} {t : qualified_type}

structure Palette where
  Label : Type
  zero : Label
  top : Label
  root : Label
  link : Label → Label → Prop
  fresh : zero ≠ top
  self : ∀ a, link a a
  fromZero : ∀ a, link zero a
  fromRoot : link root top
  closed : ∀ a, link top a → a = top

namespace Palette
variable (P : Palette)

def enter (a : P.Label) : Palette where
  Label := Option P.Label
  zero := some P.zero
  top := none
  root := some a
  link x y := P.link (x.getD a) (y.getD a) ∧ (x = none → y = none)
  fresh := by simp
  self x := ⟨P.self _, id⟩
  fromZero x := ⟨P.fromZero _, by simp⟩
  fromRoot := ⟨P.self _, by simp⟩
  closed _ h := h.2 rfl

def tag : q → P.Label → Prop
  | Mut, a => a = P.top
  | RDM, a => a = P.root
  | Imm, a => a = P.zero
  | Bot, _ => False
  | _, _ => True

def edge (a b : P.Label) : q_f → Prop
  | .RDM_f => b = a
  | .Mut_f => P.link a b
  | .Imm_f => b = P.zero
  | .RO_f => True

def classColor : q_c → P.Label
  | .Mut_c => P.top
  | .RDM_c => P.root
  | .Imm_c => P.zero

abbrev Paint := Loc → P.Label

def heapOK (ct : class_table) (h : heap) (L : P.Paint) :=
  (∀ i, r_muttype h i = some Imm_r → L i = P.zero) ∧
  ∀ i o f fd j, runtime_getObj h i = some o → FieldLookup ct o.rt_type.rctype f fd →
    getVal o.fields_map f = some (Iot j) → P.edge (L i) (L j) fd.ftype.mutability

def envOK (s : s_env) (r : r_env) (L : P.Paint) :=
  ∀ x t i, static_getType s x = some t → runtime_getVal r x = some (Iot i) →
    P.tag t.sqtype (L i)

def contextOK (r : r_env) (h : heap) :=
  ∀ i, get_this_var_mapping r.vars = some i → r_muttype h i = some Imm_r → P.root = P.zero

def extendsOn (h : heap) (L M : P.Paint) := ∀ i, i < h.length → M i = L i

variable {P} {L M : P.Paint} {a b : P.Label} {u v : q} {g : q_f}

theorem liftHeap (ok : P.heapOK ct h L) (a : P.Label) :
    (P.enter a).heapOK ct h (fun i => some (L i)) := by
  refine ⟨fun i e => congrArg some (ok.1 i e), ?_⟩
  intro i o f fd j obj lookup fld
  have e := ok.2 i o f fd j obj lookup fld
  generalize fd.ftype.mutability = g at *
  cases g with
  | Mut_f => exact ⟨e, by simp⟩
  | RO_f => trivial
  | _ => exact congrArg some e

theorem lowerHeap {N : (P.enter a).Paint} (ok : (P.enter a).heapOK ct h N) :
    P.heapOK ct h (fun i => (N i : Option P.Label).getD a) := by
  refine ⟨fun i e => congrArg (fun x : Option P.Label => x.getD a) (ok.1 i e), ?_⟩
  intro i o f fd j obj lookup fld
  have e := ok.2 i o f fd j obj lookup fld
  generalize fd.ftype.mutability = g at *
  cases g with
  | Mut_f => exact e.1
  | RO_f => trivial
  | _ => exact congrArg (fun x : Option P.Label => x.getD a) e

theorem tag_sub (tagged : P.tag u a) (sub : u ⊑ₚ v) : P.tag v a := by
  cases sub with
  | refl => exact tagged
  | rd => trivial
  | bot => contradiction

theorem tag_read (recv : P.tag u a) (edge : P.edge a b g) :
    P.tag (vpa_mutability_stype_fld_readonly_state u g) b := by
  cases u <;> cases g <;> simp [tag, Palette.edge, vpa_mutability_stype_fld_readonly_state,
    vpa_mutability_qq_readonly_state, vpa_mutability_qq_abstract_state, qf2q] at *
  all_goals grind [Palette.closed]

theorem tag_write (recv : P.tag u a) (rhs : P.tag v b)
    (sub : v ⊑ₚ vpa_mutability_stype_fld_readonly_state u g) : P.edge a b g := by
  have nl : vpa_mutability_stype_fld_readonly_state u g ≠ Lost := by
    generalize vpa_mutability_stype_fld_readonly_state u g = z at *
    cases sub <;> simp_all [tag]
  have ok := tag_sub rhs sub
  clear rhs sub
  cases u <;> cases g <;> simp [tag, Palette.edge, vpa_mutability_stype_fld_readonly_state,
    vpa_mutability_qq_readonly_state, vpa_mutability_qq_abstract_state, qf2q] at *
  all_goals grind [Palette.self]

theorem env_lift (w : wf_r_config ct s r h) (env : P.envOK s r L) (ext : P.extendsOn h L M) :
    P.envOK s r M := by
  intro x t i st val
  have valid := Forall_nth_error w.2.2.1.2.2 val
  simp [validValue] at valid
  rw [ext i valid]
  exact env _ _ _ st val

theorem env_update {v : value} (env : P.envOK s r L) (get : static_getType s x = some t)
    (good : ∀ i, v = Iot i → P.tag t.sqtype (L i)) : P.envOK s (update_r_env_value r x v) L := by
  intro y u i st val
  by_cases eq : x = y
  · subst y
    cases Option.some.inj (get.symm.trans st)
    change (r.vars.set x v)[x]? = _ at val
    rw [List.getElem?_set, ite_eq_left rfl] at val
    split at val
    · exact good _ (Option.some.inj val)
    · contradiction
  · rw [runtime_getVal_update_diff _ _ _ _ eq] at val
    exact env _ _ _ st val

theorem expr_tag (w : wf_r_config ct s r h) (heap : P.heapOK ct h L) (env : P.envOK s r L)
    (safe : readonly_state_method_scope mt) {e} (ty : expr_has_type ct s mt e t)
    (ev : eval_expr ct r h e (Iot i) OK r h) : P.tag t.sqtype (L i) := by
  cases ty with
  | null => cases ev
  | var _ get => cases ev with | var v => exact env _ _ _ get v
  | field _ get lookup =>
    cases ev with
    | field v obj fld =>
      have bs := runtime_value_base_subtype w get v (by unfold r_basetype; rw [obj]; rfl)
      have edge := heap.2 _ _ _ _ _ obj (field_inheritance_subtyping bs lookup) fld
      rcases safe with rfl | rfl <;> exact tag_read (env _ _ _ get v) edge


theorem init_tag {k k' : q_c} (agree : vpa_mutability_bound (qc2q k) k' = qc2q k)
    (arg : P.tag (adaptQ k u) a)
    (sub : adaptQ k' u ⊑ₚ vpa_mutability_constructor_fld k' g) :
    P.edge (P.classColor k) a g := by
  cases k <;> cases k' <;> first | contradiction | skip
  all_goals cases g <;> first | trivial | skip
  all_goals cases u <;> first | contradiction | exact arg | cases sub
  all_goals simp_all [tag, edge, classColor, adaptQ, qc2q, vpa_mutability_qq_abstract_state,
    Palette.fromZero, Palette.self, Palette.fromRoot]

theorem old_field_dom (wh : wf_heap ct h) {o} (obj : runtime_getObj h i = some o)
    (fld : getVal o.fields_map f = some (Iot j)) : j < h.length := by
  obtain ⟨_, e, _, fs, _, len, vals⟩ := wh i (runtime_getObj_dom obj)
  cases Option.some.inj (e.symm.trans obj)
  have d := getVal_dom fld
  rw [len] at d
  obtain ⟨_, found⟩ := gget_Some d
  obtain ⟨_, rt, _⟩ := Forall2_nth_error vals fld found
  obtain ⟨_, get, _⟩ := Option.map_eq_some_iff.mp rt
  exact runtime_getObj_dom get

theorem appendOK {k : q_c} (wh : wf_heap ct h) (heap : P.heapOK ct h L)
    (ext : P.extendsOn h L M) (new : M h.length = P.classColor k)
    (imm : qr = Imm_r → P.classColor k = P.zero)
    (edges : ∀ f fd j, FieldLookup ct c f fd → getVal vs f = some (Iot j) →
      P.edge (P.classColor k) (M j) fd.ftype.mutability) :
    P.heapOK ct (h ++ [⟨⟨qr, c⟩, vs⟩]) M := by
  have atLast := runtime_getObj_last h ⟨qr,c⟩ vs
  constructor
  · intro i eq
    obtain ⟨_, get, e⟩ := Option.map_eq_some_iff.mp eq
    have dom := runtime_getObj_dom get
    simp only [List.length_append, List.length_singleton] at dom
    by_cases old : i < h.length
    · rw [ext _ old]
      exact heap.1 i (by rw [r_muttype, ← heap_extension_preserves_objects ⟨⟨qr,c⟩,vs⟩ old]; exact eq)
    · have : i = h.length := Nat.le_antisymm (Nat.le_of_lt_succ dom) (Nat.le_of_not_gt old)
      subst i
      cases Option.some.inj (get.symm.trans atLast)
      exact new.trans (imm e)
  · intro i o f fd j get lookup fld
    have dom := runtime_getObj_dom get
    simp only [List.length_append, List.length_singleton] at dom
    by_cases old : i < h.length
    · rw [heap_extension_preserves_objects _ old] at get
      rw [ext _ old, ext _ (old_field_dom wh get fld)]
      exact heap.2 _ _ _ _ _ get lookup fld
    · have : i = h.length := Nat.le_antisymm (Nat.le_of_lt_succ dom) (Nat.le_of_not_gt old)
      subst i
      cases Option.some.inj (get.symm.trans atLast)
      rw [new]
      exact edges _ _ _ lookup fld

theorem newOK {zs k} (w : wf_r_config ct s r h) (heap : P.heapOK ct h L)
    (env : P.envOK s r L) (context : P.contextOK r h)
    (ty : stmt_typing ct s mt (.SNew x k c zs) s')
    (ev : eval_stmt ct r h (.SNew x k c zs) OK r' h') :
    ∃ M, P.extendsOn h L M ∧ P.heapOK ct h' M ∧ P.envOK s' r' M := by
  cases ty with
  | @new _ _ _ tx _ _ _ ts _ cs _ gx args _ ctor _ agree sub result =>
    cases ev with
    | @new _ _ _ _ _ _ l ctx vals this rt mu =>
      let M : P.Paint := fun i => if i = h.length then P.classColor k else L i
      have ext : P.extendsOn h L M := fun i hi => by simp [M, Nat.ne_of_lt hi]
      have new : M h.length = P.classColor k := by simp [M]
      refine ⟨M, ext, ?_, env_update (env_lift w env ext) gx ?_⟩
      · refine appendOK w.2.1 heap ext new ?_ ?_
        · intro eq
          obtain ⟨i, addr⟩ := get_this_exists_from_wf_r_config w
          cases Option.some.inj ((get_this_var_mapping_runtime_getVal addr).symm.trans this)
          cases k with
          | Mut_c => contradiction
          | Imm_c => rfl
          | RDM_c => exact context _ addr (mu.trans (congrArg some eq))
        · intro f fd j lookup fld
          obtain ⟨_, _, fs, cf, len, pars⟩ :=
            constructor_lookup_wf w.1 (constructor_sig_lookup_dom ctor) ctor
          obtain ⟨cf', found⟩ := lookup
          cases collect_fields_deterministic_rel cf cf'
          have df := gget_dom found
          rw [← len] at df
          obtain ⟨pt, pe⟩ := gget_Some df
          have ps := Forall2_nth_error pars pe found
          obtain ⟨idx, he, val⟩ := runtime_lookup_list_nth_zs rt fld
          have di := gget_dom he
          rw [← static_getType_list_preserves_length args] at di
          obtain ⟨arg, ae⟩ := gget_Some di
          have st := static_getType_list_index_strong args he ae
          have mapped : (cs.cparams.map (vpa_mutability_constructor_param k))[f]? =
              some (vpa_mutability_constructor_param k pt) := by
            rw [List.getElem?_map, show cs.cparams[f]? = some pt from pe]; rfl
          have ss := Forall2_nth_error sub ae mapped
          have good := tag_sub (env_lift w env ext _ _ _ st val) (qualified_type_subtype_q_subtype ss)
          exact init_tag (u := pt.sqtype) agree good (qualified_type_subtype_q_subtype ps)
      · intro i eq
        cases eq
        rw [new]
        apply tag_sub _ (qualified_type_subtype_q_subtype result)
        cases k <;> rfl


theorem writeOK (w : wf_r_config ct s r h) (heap : P.heapOK ct h L) (env : P.envOK s r L)
    (safe : readonly_state_method_scope mt) (ty : stmt_typing ct s mt (.SFldWrite x f y) s')
    (ev : eval_stmt ct r h (.SFldWrite x f y) OK r h') : P.heapOK ct h' L := by
  cases ty with
  | @write _ _ _ _ _ tx _ _ fd _ _ gx gy _ lookup _ sub _ =>
    cases ev with
    | @write _ _ _ _ _ loc obj _ _ val vx get _ _ vy _ =>
      have base := runtime_value_base_subtype w gx vx
        (c := obj.rt_type.rctype) (by simp [r_basetype, get])
      have field := field_inheritance_subtyping base lookup
      constructor
      · intro i e
        rw [r_muttype_update_field_preserve] at e
        exact heap.1 _ e
      · intro i o k fd' j he fl fld
        simp only [update_field, get] at he
        by_cases eq : loc = i
        · subst i
          rw [runtime_getObj_update_same _ _ _ (runtime_getObj_dom get)] at he
          cases Option.some.inj he
          change gget (update f val obj.fields_map) k = some (Iot j) at fld
          by_cases same : f = k
          · subst k
            cases field_lookup_deterministic_rel field fl
            have d := gget_dom fld
            rw [update_length] at d
            rw [update_same _ d] at fld
            cases Option.some.inj fld
            have qs := qualified_type_subtype_q_subtype sub
            rcases safe with rfl | rfl <;> exact tag_write (env _ _ _ gx vx) (env _ _ _ gy vy) qs
          · rw [update_diff _ _ same] at fld
            exact heap.2 _ _ _ _ _ get fl fld
        · rw [runtime_getObj_update_diff _ _ _ _ eq] at he
          exact heap.2 _ _ _ _ _ he fl fld

theorem write_preserves (w : wf_r_config ct s r h) (env : P.envOK s r L) (ty : stmt_typing ct s mt (.SFldWrite x y j) s')
    (ev : eval_stmt ct r h (.SFldWrite x y j) OK r h') (notTop : L i ≠ P.top)
    (obj : runtime_getObj h i = some ⟨⟨qr, c⟩, vs⟩) (prot : protected_field_condition ct c f mt) :
    ∃ ws, runtime_getObj h' i = some ⟨⟨qr, c⟩, ws⟩ ∧ vs[f]? = ws[f]? := by
  cases ev with
  | @write _ _ _ _ _ loc o slot _ v vx he _ dyn _ _ =>
    unfold update_field
    rw [he]
    by_cases same : loc = i
    · subst loc
      cases Option.some.inj (he.symm.trans obj)
      refine ⟨update y v vs, runtime_getObj_update_same _ _ _ (runtime_getObj_dom obj), ?_⟩
      by_cases eq : y = f
      · subst y
        exfalso
        cases ty with
        | @write _ _ _ _ _ tx _ _ _ k _ gx _ _ _ stat _ allow =>
          have tag := env _ _ _ gx vx
          have ne : tx.sqtype ≠ Mut := by intro e; rw [e] at tag; exact notTop tag
          rcases prot with fin | rda | strict
          · cases sf_assignability_deterministic_rel dyn fin
            contradiction
          · cases sf_assignability_deterministic_rel dyn rda
            have base := runtime_value_base_subtype w gx vx (c := c) (by simp [r_basetype, obj])
            cases sf_assignability_consistent_subtype w.1 base rda stat
            generalize tx.sqtype = u at *
            cases mt <;> cases u <;> contradiction
          · generalize tx.sqtype = u at *
            rcases strict with rfl | rfl <;> cases u <;> cases k <;> contradiction
      · exact (update_diff _ _ eq).symm
    · exact ⟨_, (runtime_getObj_update_diff _ _ _ _ same).trans obj, rfl⟩


theorem imm_color (heap : P.heapOK ct h L) {ctx} (ok : wf_r_typable ct h i t ctx)
    (imm : t.sqtype = Imm) : L i = P.zero := by
  apply heap.1
  obtain ⟨_, e, _, qual⟩ := ok
  obtain ⟨⟨⟨qr, _⟩, _⟩, get, rfl⟩ := Option.map_eq_some_iff.mp e
  rw [imm] at qual
  cases qr with
  | Mut_r => simp [qualifier_typable_context, qualifier_typable_heap, vpa_mutability_runtime] at qual
  | Imm_r => simp [r_muttype, get]

theorem rdm_argument {u v w : q} (recv : P.tag u a) (arg : P.tag v b)
    (sub : v ⊑ₚ vpa_mutability_qq_readonly_state u w) (parent : is_rdm_or_bot w) : b = a := by
  have nz : v ≠ Bot := by intro e; subst v; exact arg
  have eq : v = vpa_mutability_qq_readonly_state u w := by
    have nr : vpa_mutability_qq_readonly_state u w ≠ RO := by
      rcases parent with rfl | rfl <;> cases u <;> decide
    generalize vpa_mutability_qq_readonly_state u w = t at *
    cases sub <;> grind
  subst v
  rcases parent with rfl | rfl <;> cases u <;>
    simp [tag, vpa_mutability_qq_readonly_state, vpa_mutability_qq_abstract_state] at *
  all_goals first | cases sub <;> grind | grind

variable {m : method_name} {zs : List Var} {md : method_def}

theorem enter_env (w : wf_r_config ct s r h) (heap : P.heapOK ct h L)
    (env : P.envOK s r L) (safe : readonly_state_method_scope mt)
    (ty : stmt_typing ct s mt (.SCall x m y zs) s') (val : runtime_getVal r y = some (Iot i))
    (base : r_basetype h i = some c) (dyn : FindMethodWithName ct c m md)
    (rt : runtime_lookup_list r zs = some vs) :
    (P.enter (L i)).envOK (frame md.msignature) ⟨Iot i :: vs⟩ (fun j => some (L j)) := by
  have roots := typed_safe_call_runtime_no_mutable_roots w ty safe val base dyn
  obtain ⟨_, _, cfg⟩ := typed_call_has_wf_callee_frame w ty val base dyn rt
  intro k t j st get
  have nonmut : is_nonmutable_qualifier t.sqtype := by
    cases k with
    | zero => cases Option.some.inj (show some md.msignature.mreceiver = some t from st); exact roots.1
    | succ k => exact roots.2 t (List.mem_of_getElem? (i := k) st)
  rcases nonmut with e | e | e | e <;> rw [e]
  · trivial
  · trivial
  · change some (L j) = some (L i)
    cases k with
    | zero => exact congrArg (fun z => some (L z)) (value.Iot.inj (Option.some.inj get)).symm
    | succ k =>
      change md.msignature.mparams[k]? = some t at st
      change vs[k]? = some (Iot j) at get
      cases ty with
      | @call _ _ _ _ _ _ ts _ _ ty stat _ _ gy args _ lookup _ _ _ argSub _ =>
        have ref := runtime_call_signature_refines w gy val base dyn lookup
        have d := gget_dom st
        rw [method_signature_refinement_params_length ref] at d
        obtain ⟨pt, pe⟩ := gget_Some d
        have parent := method_signature_refinement_parameter_rdm_or_bot ref st pe (.inl e)
        rw [← argSub.length_eq] at d
        obtain ⟨a₁, ae⟩ := gget_Some d
        obtain ⟨_, idx, gv⟩ := runtime_lookup_list_nth_zs rt get
        have ga := static_getType_list_index_strong args idx ae
        have asub := Forall2_nth_error argSub ae pe
        have qs := qualified_type_subtype_q_subtype asub
        apply congrArg some
        rcases safe with rfl | rfl <;> exact rdm_argument (env _ _ _ gy val) (env _ _ _ ga gv) qs parent
  · obtain ⟨_, ok⟩ := wf_config_variable_typable cfg st get
    exact congrArg some (imm_color heap ok e)

theorem return_adapt {p z l : q} (recv : P.tag p a) (imm : z = Imm → b = P.zero) (nb : z ≠ Bot)
    (sub : vpa_mutability_qq_readonly_state p z ⊑ₚ l) (rdm : z = RDM → b = a)
    (mutRet : z = Mut → b = a) : P.tag l b := by
  apply tag_sub _ sub
  cases p <;> cases z <;> simp_all [tag, vpa_mutability_qq_readonly_state,
    vpa_mutability_qq_abstract_state]


theorem lower_tag {N : (P.enter a).Paint} {child parent : method_sig} {qt : q_r}
    (ref : method_signature_refinement ct child parent)
    (typed : wf_r_typable ct h j parent.mret qt)
    (typedChild : wf_r_typable ct h j child.mret qt)
    (ctag : (P.enter a).tag child.mret.sqtype (N j))
    (imm : qt = Imm_r → a = P.zero) (p v : q) (recv : P.tag p a)
    (sub : vpa_mutability_qq_readonly_state p parent.mret.sqtype ⊑ₚ v) :
    P.tag v ((N j : Option P.Label).getD a) := by
  have childNB : child.mret.sqtype ≠ Bot := by intro e; rw [e] at ctag; exact ctag
  have cm : child.mret.sqtype = Mut → (N j : Option P.Label).getD a = a := by
    intro e
    rw [e] at ctag
    change (N j : Option P.Label) = none at ctag
    rw [ctag]; rfl
  refine return_adapt recv ?_ ?_ sub ?_ ?_
  · intro e
    rcases method_signature_refinement_return_imm_or_bot ref e with hc | hc
    · rw [hc] at ctag
      exact congrArg (fun t : Option P.Label => t.getD a) (show N j = some P.zero from ctag)
    · contradiction
  · exact fun e => childNB (method_signature_refinement_return_bot ref e)
  · intro e
    rcases method_signature_refinement_return_concrete_or_rdm_or_bot ref
      (.inr (.inr (.inl e))) with hc | hc | hc | hc
    · exact cm hc
    · rw [hc] at ctag
      have eq : qt = Imm_r := by
        obtain ⟨rt, he, _, qual⟩ := typed
        obtain ⟨_, he', _, qual'⟩ := typedChild
        cases Option.some.inj (he'.symm.trans he)
        rw [e] at qual
        rw [hc] at qual'
        generalize rt.rqtype = qv at *
        cases qt <;> cases qv <;> simp_all [qualifier_typable_context, qualifier_typable_heap,
          vpa_mutability_runtime]
      exact (congrArg (fun t : Option P.Label => t.getD a)
        (show N j = some P.zero from ctag)).trans (imm eq).symm
    · rw [hc] at ctag
      exact congrArg (fun t : Option P.Label => t.getD a) (show N j = some a from ctag)
    · contradiction
  · intro e
    exact cm ((method_signature_refinement_return_mut_or_bot ref e).resolve_right childNB)

theorem call_env {out : r_env} {v : value} {N : (P.enter (L i)).Paint}
    (w : wf_r_config ct s r h) (heap : P.heapOK ct h L) (env : P.envOK s r L)
    (safe : readonly_state_method_scope mt) (ty : stmt_typing ct s mt (.SCall x m y zs) s')
    (val : runtime_getVal r y = some (Iot i)) (base : r_basetype h i = some c)
    (dyn : FindMethodWithName ct c m md) (args : runtime_lookup_list r zs = some vs)
    (body : eval_stmt ct ⟨Iot i :: vs⟩ h md.mbody.mbody_stmt OK out h')
    (ret : runtime_getVal out md.mbody.mreturn = some v)
    (ext : (P.enter (L i)).extendsOn h (fun j => some (L j)) N)
    (post : ∀ sEnd, stmt_typing ct (frame md.msignature) md.msignature.mscope
      md.mbody.mbody_stmt sEnd → (P.enter (L i)).envOK sEnd out N) :
    P.envOK s' (update_r_env_value r x v) (fun j => (N j : Option P.Label).getD (L i)) := by
  obtain ⟨_, _, _, bs, _, _, wf, _, cfg⟩ := typed_call_target w ty val base dyn args
  rw [← wf_method_receiver_class wf] at bs
  obtain ⟨_, sEnd, _, typed, _, get, sub, _⟩ := wf
  have colors := post sEnd typed
  have cfg' := preservation_pico cfg typed body
  have addr := eval_stmt_preserves_receiver_addr_typed typed body (i := i) rfl
  obtain ⟨qt, mu⟩ := receiver_mutability_exists_wf_renv cfg.2.2.1 (i := i) rfl
  obtain ⟨_, obj, _⟩ := Option.map_eq_some_iff.mp mu
  have mu' := eval_stmt_preserves_r_muttype body mu (runtime_getObj_dom obj)
  have ext' : P.extendsOn h L (fun j => (N j : Option P.Label).getD (L i)) :=
    fun j hj => congrArg (fun t : Option P.Label => t.getD (L i)) (ext j hj)
  cases ty with
  | call _ gx gy _ _ stat _ result _ _ _ =>
    apply env_update (env_lift w env ext') gx
    intro j eq
    subst v
    have ok := (config_get addr mu' cfg' get ret).sub cfg'.2.1 sub
    have ref := runtime_call_signature_refines w gy val base dyn stat
    have info := runtime_info w.2.1 base mu
    have parent := refinement_preserves_return_typability ref
      (fun _ _ sub => runtime_qualifier_agrees_with_super_bound w.1 sub info) bs
      (show wf_r_typable ct h' j md.msignature.mret qt from ok)
    have ctag := tag_sub (colors _ _ _ get ret) (qualified_type_subtype_q_subtype sub)
    have qs := qualified_type_subtype_q_subtype result
    apply lower_tag (N := N) ref parent ok ctag (fun e => heap.1 i (mu.trans (congrArg some e)))
      _ _ (env _ _ _ gy val)
    rcases safe with rfl | rfl <;> exact qs


theorem output_unique {u} (ty : stmt_typing ct s mt st s') (other : stmt_typing ct s mt st u) :
    s' = u := by
  induction ty generalizing u <;> cases other <;> first | rfl | grind

theorem ctx_after (w : wf_r_config ct s r h) (context : P.contextOK r h)
    (ty : stmt_typing ct s mt st s') (ev : eval_stmt ct r h st OK r' h') :
    P.contextOK r' h' := by
  intro i addr mu
  have he := eval_stmt_preserves_receiver_addr_typed_backwards w ty ev addr
  obtain ⟨_, e, d⟩ := w.2.2.1.2.1
  cases Option.some.inj (e.symm.trans he)
  exact context _ he (eval_stmt_preserves_r_muttype_backwards ev mu d)

theorem preserve_colors (w : wf_r_config ct s r h) (heap : P.heapOK ct h L) (env : P.envOK s r L)
    (context : P.contextOK r h) (safe : readonly_state_method_scope mt)
    (ty : stmt_typing ct s mt st s') (ev : eval_stmt ct r h st OK r' h') :
    ∃ M, P.extendsOn h L M ∧ P.heapOK ct h' M ∧ P.envOK s' r' M := by
  generalize eq : OK = res at ev
  induction ev generalizing P L mt s s' with
  | skip => cases ty; exact ⟨L, fun _ _ => rfl, heap, env⟩
  | @decl r h t x _ =>
    cases ty with
    | decl =>
      refine ⟨L, fun _ _ => rfl, heap, ?_⟩
      intro y u i get val
      change (r.vars ++ [Null_a])[y]? = _ at val
      have d := gget_dom val
      simp only [List.length_append, List.length_singleton] at d
      by_cases old : y < r.vars.length
      · rw [List.getElem?_append_left old] at val
        rw [← w.2.2.2.2.1] at old
        exact env _ _ _ ((List.getElem?_append_left old).symm.trans get) val
      · have : y = r.vars.length := Nat.le_antisymm (Nat.le_of_lt_succ d) (Nat.le_of_not_gt old)
        subst y
        rw [List.getElem?_concat_length] at val
        cases val
  | assign _ eval =>
    cases ty with
    | assign _ te _ _ get sub =>
      refine ⟨L, fun _ _ => rfl, heap, env_update env get ?_⟩
      intro j e
      subst_vars
      exact tag_sub (expr_tag w heap env safe te eval) (qualified_type_subtype_q_subtype sub)
  | write vx get fld dyn vy allowed =>
    have good := writeOK w heap env safe ty (.write vx get fld dyn vy allowed)
    cases ty
    exact ⟨L, fun _ _ => rfl, good, env⟩
  | new this args mu => exact newOK w heap env context ty (.new this args mu)
  | @call r h x m y zs i c md vs out h' v val base dyn args body ret ih =>
    obtain ⟨sEnd, typed, cfg⟩ := typed_call_has_wf_callee_frame w ty val base dyn args
    have sc := readonly_state_submethod safe (dynamic_scope w ty val base dyn)
    have ctx : (P.enter (L i)).contextOK ⟨Iot i :: vs⟩ h := by
      intro j addr mu
      cases Option.some.inj (show some i = some j from addr)
      exact congrArg some (heap.1 i mu)
    obtain ⟨N, ext, hp, colors⟩ := ih cfg (liftHeap heap (L i))
      (enter_env w heap env safe ty val base dyn args) ctx sc typed rfl
    refine ⟨_, ?_, lowerHeap hp, call_env w heap env safe ty val base dyn args body ret ext ?_⟩
    · exact fun j hj => congrArg (fun z : Option P.Label => z.getD (L i)) (ext j hj)
    · intro post other
      rw [← output_unique typed other]
      exact colors
  | seq first _ ih jk =>
    cases ty with
    | seq _ fst snd =>
      obtain ⟨M, ext, hp, colors⟩ := ih w heap env context safe fst rfl
      obtain ⟨N, ext', hp', colors'⟩ := jk (preservation_pico w fst first) hp colors
        (ctx_after w context fst first) safe snd eq
      exact ⟨N, fun i hi => (ext' i (Nat.lt_of_lt_of_le hi (heap_grows first))).trans (ext i hi),
        hp', colors'⟩
  | _ => grind

theorem preserve_slot (w : wf_r_config ct s r h) (heap : P.heapOK ct h L) (env : P.envOK s r L)
    (context : P.contextOK r h) (safe : readonly_state_method_scope mt)
    (ty : stmt_typing ct s mt st s') (ev : eval_stmt ct r h st OK r' h') (notTop : L i ≠ P.top)
    (obj : runtime_getObj h i = some ⟨⟨qr, c⟩, vs⟩) (prot : protected_field_condition ct c f mt) :
    ∃ ws, runtime_getObj h' i = some ⟨⟨qr, c⟩, ws⟩ ∧ vs[f]? = ws[f]? := by
  generalize eq : OK = res at ev
  induction ev generalizing P L mt s s' vs with
  | write vx get fld dyn vy allowed =>
    exact write_preserves w env ty (.write vx get fld dyn vy allowed) notTop obj prot
  | new => exact ⟨_, runtime_getObj_app_left _ (runtime_getObj_dom obj) obj, rfl⟩
  | @call r h x m y zs l cy md vals out h' v val base dyn args body ret ih =>
    obtain ⟨_, typed, cfg⟩ := typed_call_has_wf_callee_frame w ty val base dyn args
    have sub := dynamic_scope w ty val base dyn
    have ctx : (P.enter (L l)).contextOK ⟨Iot l :: vals⟩ h := by
      intro j addr mu
      cases Option.some.inj (show some l = some j from addr)
      exact congrArg some (heap.1 l mu)
    exact ih cfg (liftHeap heap (L l)) (enter_env w heap env safe ty val base dyn args)
      ctx (readonly_state_submethod safe sub) typed (by intro e; cases e) obj (protected_sub prot sub) rfl
  | seq first _ ih jk =>
    cases ty with
    | seq _ fst snd =>
      obtain ⟨_, mid, left⟩ := ih w heap env context safe fst notTop obj prot rfl
      obtain ⟨M, ext, hp, colors⟩ := preserve_colors w heap env context safe fst first
      have ne : M i ≠ P.top := by rw [ext i (runtime_getObj_dom obj)]; exact notTop
      obtain ⟨_, last, right⟩ := jk (preservation_pico w fst first) hp colors
        (ctx_after w context fst first) safe snd ne mid prot eq
      exact ⟨_, last, left.trans right⟩
  | _ => first | contradiction | exact ⟨_, obj, rfl⟩ | grind

end Palette
end Pico
