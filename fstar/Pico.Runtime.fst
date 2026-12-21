module Pico.Runtime
open Pico.Syntax
open Pico.Helpers
open Pico.Subtyping
open Pico.ViewpointAdaptation
open Pico.Lookup
open Pico.Typing
open Pico.Refinement
open FStar.List.Tot

let this_loc (vs:list value) = match vs with Iot i::_ -> Some i | _ -> None
let this_type (g:s_env) = match g with a::_ -> Some a | _ -> None
let r_type (h:heap) (i:nat) = match gget h i with Some o -> Some o.rt_type | None -> None
let r_muttype (h:heap) (i:nat) = match r_type h i with Some a -> Some a.rqtype | None -> None
let r_basetype (h:heap) (i:nat) = match r_type h i with Some a -> Some a.rctype | None -> None
let update_field (h:heap) (i f:nat) (v:value) =
  match gget h i with
  | None -> h
  | Some o -> update h i (set_fields_map o (update o.fields_map f v))
let set_var (r:r_env) (x:var) (v:value) = set_vars r (update r.vars x v)

let get_this_var_mapping_app_null_last (vs:list value)
  : Lemma (this_loc (vs @ [Null_a]) == this_loc vs) = match vs with [] | _::_ -> ()
let get_this_var_mapping_update_vars_app_null (r:r_env)
  : Lemma (this_loc (set_vars r (r.vars @ [Null_a])).vars == this_loc r.vars) =
  get_this_var_mapping_app_null_last r.vars
let update_field_length (h:heap) (i f:nat) (v:value) : Lemma
  (length (update_field h i f v) == length h) = match gget h i with None | Some _ -> ()
let get_this_qualified_type_nth_error (g:s_env) (a:qualified_type)
  : Lemma (this_type g == Some a ==> gget g 0 == Some a) = match g with [] | _::_ -> ()
let get_this_var_mapping_runtime_getVal (r:r_env) (i:nat)
  : Lemma (this_loc r.vars == Some i ==> gget r.vars 0 == Some (Iot i)) =
  match r.vars with [] | _::_ -> ()
let vpa_mutability_tt_sctype_abstract_state (a b:qualified_type) : Lemma
  ((vpa_mutability_tt_abstract_state a b).sctype == b.sctype) = ()
let vpa_mutability_tt_sctype_readonly_state (a b:qualified_type) : Lemma
  ((vpa_mutability_tt_readonly_state a b).sctype == b.sctype) = ()
let forall2_nth_error_prop (#a #b:Type0) (p:a -> b -> prop) (xs:list a) (ys:list b) (i:nat) (x:a) (y:b)
  : Lemma (requires all2 p xs ys /\ gget xs i == Some x /\ gget ys i == Some y)
          (ensures p x y) = forall2_nth_error p xs ys i x y
let rec forall2_length (#a #b:Type0) (p:a -> b -> prop) (xs:list a) (ys:list b)
  : Lemma (requires all2 p xs ys) (ensures length xs == length ys) (decreases xs) =
  match xs, ys with [], [] -> () | _::us, _::vs -> forall2_length p us vs
let nth_error_update_neq (#a:Type0) (xs:list a) (i j:nat) (v:a)
  : Lemma (requires i <> j) (ensures gget (update xs i v) j == gget xs j) = update_diff xs i j v
let heap_extension_preserves_objects (h:heap) (o:obj) (i:nat)
  : Lemma (requires i < length h) (ensures gget (h @ [o]) i == gget h i) = get_old h i o

let wf_rtypeuse (t:class_table) (r:q_r) (c:nat) : prop =
  c < length t /\ (exists b. class_bound t c == Some b /\ (b == RDM_c \/ bound_q b == runtime_q r))
let context_ok (r:q_r) (x:q) (k:q_r) : prop =
  let y = vpa_mutability_runtime k x in y == runtime_q r \/ y == RO \/ y == Lost
let heap_ok (r:q_r) (x:q) : prop = x == runtime_q r \/ x == RO
let valid_value (h:heap) (v:value) : prop = match v with Null_a -> True | Iot i -> i < length h
let wf_renv (r:r_env) (h:heap) : prop =
  0 < length r.vars /\ (exists (i:nat). this_loc r.vars == Some i /\ i < length h) /\ all (valid_value h) r.vars

noeq type slot_ok (t:class_table) (h:heap) (k:q_r) : value -> field_def -> Type0 =
  | NullSlot : f:field_def -> slot_ok t h k Null_a f
  | RefSlot : i:nat -> f:field_def -> a:runtime_type{r_type h i == Some a /\
      heap_ok a.rqtype (vpa_mutability_rec_fld k f.ftype.mutability)} ->
      base_subtype t a.rctype f.ftype.f_base_type -> slot_ok t h k (Iot i) f
noeq type wf_obj (t:class_table) (h:heap) (i:nat) = {
  item:o:obj{gget h i == Some o /\ wf_rtypeuse t o.rt_type.rqtype o.rt_type.rctype};
  defs:fs:list field_def{length item.fields_map == length fs};
  collected:collect_fields t item.rt_type.rctype defs;
  slots_ok:pairs (slot_ok t h item.rt_type.rqtype) item.fields_map defs
}
let wf_heap (t:class_table) (h:heap) = i:nat{i < length h} -> Tot (wf_obj t h i)
noeq type wf_r_typable (t:class_table) (h:heap) (i:nat) (a:qualified_type) (k:q_r) = {
  actual:b:runtime_type{r_type h i == Some b /\ context_ok b.rqtype a.sqtype k};
  base:base_subtype t actual.rctype a.sctype
}
noeq type typed_value (t:class_table) (h:heap) (k:q_r) : value -> qualified_type -> Type0 =
  | NullVal : a:qualified_type -> typed_value t h k Null_a a
  | RefVal : i:nat -> a:qualified_type -> wf_r_typable t h i a k -> typed_value t h k (Iot i) a
noeq type config (t:class_table) (g:s_env) (r:r_env) (h:heap) = {
  table:wf_class_table t;
  objects:wf_heap t h;
  env_ok:u:unit{wf_renv r h /\ wf_senv t g /\ length g == length r.vars};
  correspondence:(i:nat{this_loc r.vars == Some i} -> k:q_r{r_muttype h i == Some k} ->
    Tot (pairs (typed_value t h k) r.vars g))
}

let qualifier_typable_subtype (#t:class_table) (#a #b:qualified_type) (r k:q_r) (s:qualified_subtype t a b)
  : Lemma (context_ok r a.sqtype k ==> context_ok r b.sqtype k) =
  qualified_type_subtype_q_subtype s
let wf_r_typable_subtype (#t:class_table) (#h:heap) (#i:nat) (#a #b:qualified_type) (#k:q_r)
  (_:wf_heap t h) (u:wf_r_typable t h i a k) (s:qualified_subtype t a b) : Tot (wf_r_typable t h i b k) =
  qualifier_typable_subtype u.actual.rqtype k s;
  {actual=u.actual; base=BaseTrans u.base (qualified_type_subtype_base_subtype s)}

let rec runtime_lookup_list_preserves_length (r:r_env) (xs:list var) (vs:list value)
  : Lemma (requires lookup_list r.vars xs == Some vs) (ensures length vs == length xs) (decreases xs) =
  match xs, vs with [], [] -> () | _::ys, _::ws -> runtime_lookup_list_preserves_length r ys ws

let rec runtime_lookup_list_preserves_wf_values (r:r_env) (h:heap) (xs:list var) (vs:list value)
  : Lemma (requires wf_renv r h /\ lookup_list r.vars xs == Some vs)
          (ensures all (valid_value h) vs) (decreases xs) =
  match xs, vs with
  | [], [] -> ()
  | i::ys, v::ws -> forall_nth_error (valid_value h) r.vars i v; runtime_lookup_list_preserves_wf_values r h ys ws

let rec runtime_lookup_list_preserves_typing (#t:class_table) (#g:s_env) (#r:r_env) (#h:heap)
  (w:config t g r h) (i:nat{this_loc r.vars == Some i}) (k:q_r{r_muttype h i == Some k})
  (xs:list var) (vs:list value{lookup_list r.vars xs == Some vs}) (ts:s_env{lookup_list g xs == Some ts})
  : Tot (pairs (typed_value t h k) vs ts) (decreases xs) =
  match xs, vs, ts with
  | [], [], [] -> PNil
  | x::ys, v::ws, a::us ->
    PCons (pairs_at (w.correspondence i k) x v a) (runtime_lookup_list_preserves_typing w i k ys ws us)

type outcome = | OK | NPE | MUTATIONEXP
noeq type eval_expr (t:class_table) (r:r_env) (h:heap) : expr -> value -> outcome -> r_env -> heap -> Type0 =
  | NullE : eval_expr t r h ENull Null_a OK r h
  | VarE : x:var -> v:value{gget r.vars x == Some v} -> eval_expr t r h (EVar x) v OK r h
  | ReadE : x:var -> i:nat{gget r.vars x == Some (Iot i)} -> o:obj{gget h i == Some o} ->
      n:nat -> v:value{gget o.fields_map n == Some v} -> eval_expr t r h (EField x n) v OK r h
  | NullRead : x:var{gget r.vars x == Some Null_a} -> n:nat -> eval_expr t r h (EField x n) Null_a NPE r h

let eval_expr_deterministic (#t:class_table) (#r #s #u:r_env) (#h #j #l:heap) (#e:expr)
  (#v #w:value) (#k #m:outcome) (x:eval_expr t r h e v k s j) (y:eval_expr t r h e w m u l)
  : Lemma (v == w /\ k == m /\ s == u /\ j == l) =
  match x with
  | NullE -> (match y with NullE -> ())
  | VarE _ _ -> (match y with VarE _ _ -> ())
  | ReadE _ _ _ _ _ -> (match y with ReadE _ _ _ _ _ -> ())
  | NullRead _ _ -> (match y with NullRead _ _ -> ())

let read_qualifier (s:method_scope) (k r z:q_r) (x:q) (f:field_def)
  : Lemma (context_ok r x k /\ heap_ok z (vpa_mutability_rec_fld r f.ftype.mutability) ==>
           context_ok z (field_view s x f).sqtype k) =
  match f.ftype.mutability with Imm_f | Mut_f | RDM_f | RO_f -> ()

let typed_read (#t:class_table) (#h:heap) (#k:q_r) (#i:nat) (#a:qualified_type) (s:method_scope)
  (wh:wf_heap t h) (u:wf_r_typable t h i a k) (o:obj{gget h i == Some o}) (n:nat) (f:field_def)
  (fd:field_lookup t a.sctype n f) (v:value{gget o.fields_map n == Some v})
  : Tot (typed_value t h k v (field_view s a.sqtype f)) =
  let obj_w = wh i in
  let Lookup fs layout = field_inheritance_subtyping u.base fd in
  collect_fields_deterministic_rel layout obj_w.collected;
  let slot = pairs_at obj_w.slots_ok n v f in
  let target = field_view s a.sqtype f in
  match slot with
  | NullSlot _ -> NullVal target
  | RefSlot j _ b sub ->
    read_qualifier s k u.actual.rqtype b.rqtype a.sqtype f;
    RefVal j target {actual=b; base=sub}

let expr_eval_preservation (#t:class_table) (#g:s_env) (#r #u:r_env) (#h #j:heap)
  (#e:expr) (#s:method_scope) (#a:qualified_type) (#v:value)
  (i:nat{this_loc r.vars == Some i}) (k:q_r{r_muttype h i == Some k})
  (w:config t g r h) (et:expr_has_type t g s e a) (ev:eval_expr t r h e v OK u j)
  : Tot (typed_value t h k v a) =
  match ev with
  | NullE -> NullVal a
  | VarE x y ->
    let TVar _ b = et in pairs_at (w.correspondence i k) x y b
  | ReadE x l o n y ->
    let TField _ b _ f fd = et in
    let RefVal _ _ self = pairs_at (w.correspondence i k) x (Iot l) b in
    typed_read s w.objects self o n f fd y
