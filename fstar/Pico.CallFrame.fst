module Pico.CallFrame
open Pico.Syntax
open Pico.Helpers
open Pico.Subtyping
open Pico.ViewpointAdaptation
open Pico.Lookup
open Pico.Typing
open Pico.Refinement
open FStar.List.Tot
open Pico.Runtime
open Pico.Bigstep
open Pico.Dispatch
open Pico.Properties
open Pico.HeapChange

let receiver_qual (m:method_scope) (a b:qualified_type) (k p:q_r) : Lemma
  (context_ok k a.sqtype p /\ qsub a.sqtype (call_view m a b).sqtype ==> context_ok k b.sqtype k) = ()
let parameter_qual (m:method_scope) (a b:qualified_type) (k p r:q_r) (x:q) : Lemma
  (context_ok k a.sqtype p /\ context_ok r x p /\ qsub x (call_view m a b).sqtype ==> context_ok r b.sqtype k) = ()
let rec parameter_args (#t:class_table) (#h:heap) (#p:q_r) (m:method_scope)
  (a:qualified_type) (k:q_r{context_ok k a.sqtype p}) (#vs:list value) (#ts #ps:s_env)
  (values:pairs (typed_value t h p) vs ts)
  (params:pairs (fun x b -> qualified_subtype t x (call_view m a b)) ts ps)
  : Tot (pairs (typed_value t h k) vs ps) (decreases params) =
  match params with
  | PNil -> let PNil = values in PNil
  | PCons #_ #_ #_ #x #b #_ #_ s ss ->
    let PCons #_ #_ #_ #v #_ #_ #_ z zs = values in
    let value_ok : typed_value t h k v b =
      match z with
      | NullVal _ -> NullVal b
      | RefVal i _ u ->
        qualified_type_subtype_q_subtype s;
        parameter_qual m a b k p u.actual.rqtype x.sqtype;
        let path : base_subtype t u.actual.rctype b.sctype = BaseTrans u.base (qualified_type_subtype_base_subtype s) in
        RefVal i b {actual=u.actual; base=path} in
    PCons value_ok (parameter_args m a k zs ss)

let static_frame (#t:class_table) (#h:heap) (#r:r_env) (#g:s_env) (m:method_scope)
  (w:config t g r h) (y:nat) (i:nat{gget r.vars y == Some (Iot i)})
  (a:qualified_type{gget g y == Some a}) (#n:nat) (#u:method_def) (fd:find_method t n a.sctype u)
  (xs:list var) (ts:s_env{lookup_list g xs == Some ts}) (vs:list value{lookup_list r.vars xs == Some vs})
  (rc:receiver_ok t m a u.msignature.mreceiver)
  (args:pairs (fun x b -> qualified_subtype t x (call_view m a b)) ts u.msignature.mparams)
  : Tot (config t (initial_env u.msignature) (frame i vs) h) =
  let _ = w.env_ok in
  senv_var_domain t g y a;
  let (| _, body |) = method_body_well_typed_by_find w.table fd in
  stmt_typing_wf_env body;
  let l = get_this_exists_from_wf_r_config w in
  let p = receiver_mutability_exists_from_bound h l in
  let RefVal _ _ src = pairs_at (w.correspondence l p) y (Iot i) a in
  let k = src.actual.rqtype in
  let b = u.msignature.mreceiver in
  let self : wf_r_typable t h i b k =
    match rc with
    | Ordinary s ->
      qualified_type_subtype_q_subtype s;
      receiver_qual m a b k p;
      let path : base_subtype t src.actual.rctype b.sctype = BaseTrans src.base (qualified_type_subtype_base_subtype s) in
      {actual=src.actual; base=path}
    | Special _ path -> {actual=src.actual; base=BaseTrans src.base path} in
  let values = runtime_lookup_list_preserves_typing w l p xs vs ts in
  let params = parameter_args m a k values args in
  pairs_len params;
  runtime_lookup_list_preserves_wf_values r h xs vs;
  {table=w.table; objects=w.objects; env_ok=();
   correspondence=(fun _ _ -> PCons (RefVal i b self) params)}

let callee_frame_wf_abs (#t:class_table) (#h:heap) (#r:r_env) (#g:s_env)
  (w:config t g r h) (y:nat) (i:nat{gget r.vars y == Some (Iot i)}) (c:nat{r_basetype h i == Some c})
  (a:qualified_type{gget g y == Some a}) (#n:nat) (#u:method_def) (fd:find_method t n a.sctype u)
  (xs:list var) (ts:s_env{lookup_list g xs == Some ts}) (l:qualified_type{this_type g == Some l})
  (vs:list value{lookup_list r.vars xs == Some vs}) (rc:receiver_ok t AbstractState a u.msignature.mreceiver)
  (args:pairs (fun x b -> qualified_subtype t x (call_view AbstractState a b)) ts u.msignature.mparams)
  : Tot (config t (initial_env u.msignature) (frame i vs) h) =
  static_frame AbstractState w y i a fd xs ts vs rc args

let callee_frame_wf_rs_ts (#t:class_table) (#h:heap) (#r:r_env) (#g:s_env)
  (w:config t g r h) (y:nat) (i:nat{gget r.vars y == Some (Iot i)}) (c:nat{r_basetype h i == Some c})
  (a:qualified_type{gget g y == Some a}) (#n:nat) (#u:method_def) (fd:find_method t n a.sctype u)
  (xs:list var) (ts:s_env{lookup_list g xs == Some ts}) (l:qualified_type{this_type g == Some l})
  (vs:list value{lookup_list r.vars xs == Some vs}) (rc:receiver_ok t ReadonlyState a u.msignature.mreceiver)
  (args:pairs (fun x b -> qualified_subtype t x (call_view ReadonlyState a b)) ts u.msignature.mparams)
  : Tot (config t (initial_env u.msignature) (frame i vs) h) =
  static_frame ReadonlyState w y i a fd xs ts vs rc args

let typed_call_target (#t:class_table) (#h:heap) (#r:r_env) (#g #z:s_env) (#m:method_scope)
  (#x #n #y:nat) (#xs:list var) (w:config t g r h) (ht:stmt_typing t m g (SCall x n y xs) z)
  (i:nat{gget r.vars y == Some (Iot i)}) (#c:nat{r_basetype h i == Some c}) (#d:method_def)
  (fd:find_method t n c d) (vs:list value{lookup_list r.vars xs == Some vs})
  : Tot (selected t c d & config t (initial_env d.msignature) (frame i vs) h) =
  let TCall _ _ _ _ a _ ts _ _ _ stat _ rc args = ht in
  let start = static_frame m w y i a stat xs ts vs rc args in
  r_basetype_in_dom w.objects i c;
  let sel = method_lookup_in_wellformed_inherited w.table fd in
  wf_method_receiver_class sel.well_formed;
  let rel = runtime_call_signature_refines w y a i fd stat in
  (sel, refinement_preserves_callee_frame rel start sel.path)

let typed_call_has_wf_callee_frame (#t:class_table) (#h:heap) (#r:r_env) (#g #z:s_env) (#m:method_scope)
  (#x #n #y:nat) (#xs:list var) (w:config t g r h) (ht:stmt_typing t m g (SCall x n y xs) z)
  (i:nat{gget r.vars y == Some (Iot i)}) (#c:nat{r_basetype h i == Some c}) (#d:method_def)
  (fd:find_method t n c d) (vs:list value{lookup_list r.vars xs == Some vs})
  : Tot (b:s_env & (stmt_typing t d.msignature.mscope (initial_env d.msignature) d.mbody.mbody_stmt b &
                    config t (initial_env d.msignature) (frame i vs) h)) =
  let sel,cfg = typed_call_target w ht i fd vs in
  (| sel.well_formed.output, (sel.well_formed.typed,cfg) |)

let typed_safe_call_runtime_no_mutable_roots (#t:class_table) (#h:heap) (#r:r_env) (#g #z:s_env) (#m:method_scope)
  (#x #n #y:nat) (#xs:list var) (w:config t g r h) (ht:stmt_typing t m g (SCall x n y xs) z)
  (i:nat{gget r.vars y == Some (Iot i)}) (#c:nat{r_basetype h i == Some c}) (#d:method_def)
  (fd:find_method t n c d)
  : Lemma (requires readonly_scope m) (ensures no_mutable_roots d.msignature) =
  let TCall _ _ _ _ a _ _ _ _ u stat _ _ _ = ht in
  runtime_call_scope_eq w y a i fd stat;
  readonly_state_submethod u.msignature.mscope m;
  r_basetype_in_dom w.objects i c;
  wf_method_readonly_roots (method_lookup_in_wellformed_inherited w.table fd).well_formed
