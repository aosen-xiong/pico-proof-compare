module Pico.LabelCall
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
open Pico.CallFrame
open Pico.Soundness
open Pico.Reachability
open Pico.Writes
open Pico.Immutable
open Pico.Confinement
open Pico.ReadonlyFrame
open Pico.Labels
open Pico.LabelHeap

let frozen_var (#p:palette) (#l:paint) (#t:class_table) (#h:heap) (#r:r_env) (#g:s_env)
 (w:config t g r h) (gr:graph_ok p l t h)
 (x:nat) (a:qualified_type{gget g x == Some a /\ a.sqtype == Imm}) (i:nat{gget r.vars x == Some (Iot i)})
 : Lemma (l i == p.lo) =
 let (| _, u |) = wf_config_variable_typable w x a i in
 let _ = u.actual in let Some o = gget h i in gr.frozen i o
let prev (k:nat) : Tot (i:nat{k > 0 ==> i + 1 == k}) = if k = 0 then 0 else k-1
let enter_env (#p:palette) (#l:paint) (#t:class_table) (#h:heap) (#r:r_env) (#g:s_env)
 (w:config t g r h) (gr:graph_ok p l t h) (env:vars_ok p l g r)
 (#m:method_scope{readonly_scope m}) (#z:s_env) (#x #n #y:nat) (#xs:list nat)
 (ht:stmt_typing t m g (SCall x n y xs) z)
 (i:nat{gget r.vars y == Some (Iot i)}) (#c:nat{r_basetype h i == Some c}) (#d:method_def)
 (fd:find_method t n c d) (vs:list value{lookup_list r.vars xs == Some vs})
 (cfg:config t (initial_env d.msignature) (frame i vs) h)
 : Tot (vars_ok (enter p (l i)) (lift l) (initial_env d.msignature) (frame i vs)) =
 let TCall _ _ _ _ a _ ts _ _ u stat _ _ args = ht in
 let rel = runtime_call_signature_refines w y a i fd stat in
 typed_safe_call_runtime_no_mutable_roots w ht i fd;
 fun k b j ->
  forall_nth_error nonmutable (initial_env d.msignature) k b;
  if b.sqtype = Imm then frozen_var cfg gr k b j
  else if k = 0 then () else if b.sqtype = RDM then (
    let idx = prev k in
    method_signature_refinement_params_length rel;
    let Some v = gget u.msignature.mparams idx in
    method_signature_refinement_parameter_rdm_or_bot rel idx b v;
    let (| q0, sub |) = left_at args idx v in
    arg_mark env xs vs ts idx q0 j; env y a i;
    qualified_type_subtype_q_subtype sub;
    tag_sub p (l j) q0.sqtype (call_view m a v).sqtype)
  else ()
let ret_tag (p:palette) (x y:nat) (a:q) : prop =
 match a with Mut | RDM -> y == x | Imm -> y == p.lo | Bot -> False | RO | Lost -> True
let rec ret_refine (#p:palette) (#l:paint) (#t:class_table) (#h:heap) (#r:r_env) (#g:s_env)
 (w:config t g r h) (gr:graph_ok p l t h) (i:nat) (o:obj{gget h i == Some o})
 (#a #u:method_sig) (rel:refines t a u) (s:base_subtype t o.rt_type.rctype a.mreceiver.sctype)
 (y:nat{ret_tag p (l i) y a.mret.sqtype})
 : Lemma (requires a.mreceiver.sctype < length t) (ensures ret_tag p (l i) y u.mret.sqtype) (decreases rel) =
 match rel with
 | Same _ -> ()
 | Step _ _ b _ comp ->
   heap_agrees w.table w.objects i o.rt_type.rqtype s b;
   (if b = Imm_c then gr.frozen i o);
   qualified_type_subtype_q_subtype comp.ret_sub
 | Chain left right ->
   base_subtype_domain s;
   let mid = method_signature_refinement_receiver_base left () in
   base_subtype_domain mid;
   ret_refine w gr i o left s y;
   ret_refine w gr i o right (BaseTrans s mid) y

let ret_view (p:palette) (x y:nat) (a b:q)
 : Lemma (tag p a x /\ ret_tag p x y b ==> tag p (vpa_mutability_qq_readonly_state a b) y) = ()
let call_env (#p:palette) (#l:paint) (#t:class_table) (#h:heap) (#r:r_env) (#g:s_env)
 (w:config t g r h) (gr:graph_ok p l t h) (env:vars_ok p l g r)
 (#m:method_scope{readonly_scope m}) (#z:s_env) (#x #n #y:nat) (#xs:list nat)
 (ht:stmt_typing t m g (SCall x n y xs) z)
 (i:nat{gget r.vars y == Some (Iot i)}) (#c:nat{r_basetype h i == Some c}) (#d:method_def)
 (fd:find_method t n c d) (vs:list value{lookup_list r.vars xs == Some vs})
 (sel:selected t c d) (#s:r_env) (#u:paint)
 (post:vars_ok (enter p (l i)) u sel.well_formed.output s)
 (keep:keeps (lift l) h u) (v:value{gget s.vars d.mbody.mreturn == Some v})
 : Tot (vars_ok p (down (l i) u) z (set_var r x v)) =
 let TCall _ _ target _ a _ _ _ _ stat fd0 ret _ _ = ht in
 let rel = runtime_call_signature_refines w y a i fd fd0 in
 let wf = sel.well_formed in
 let lower_keep:keeps l h (down (l i) u) = fun j -> keep j in
 let old = lift_env w env lower_keep in
 (match v with
  | Null_a -> ()
  | Iot j ->
    let Some o = gget h i in
    wf_method_receiver_class wf;
    base_subtype_domain sel.path;
    post d.mbody.mreturn wf.result_type j;
    qualified_type_subtype_q_subtype wf.result_sub;
    tag_sub (enter p (l i)) (u j) wf.result_type.sqtype d.msignature.mret.sqtype;
    let z0 = lower (l i) (u j) in
    assert (ret_tag p (l i) z0 d.msignature.mret.sqtype);
    ret_refine w gr i o rel sel.path z0;
    env y a i; ret_view p (l i) z0 a.sqtype stat.msignature.mret.sqtype;
    qualified_type_subtype_q_subtype ret;
    tag_sub p z0 (call_view m a stat.msignature.mret).sqtype target.sqtype);
 mark_update old x target v
