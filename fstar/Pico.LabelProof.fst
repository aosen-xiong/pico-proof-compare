module Pico.LabelProof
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
open Pico.LabelCall

noeq type result (p:palette) (l:paint) (t:class_table) (m:method_scope) (h j:heap) (z:s_env) (s:r_env) = {
 after:paint;
 graph:graph_ok p after t j;
 kept:keeps l h after;
 vars:vars_ok p after z s;
 safe:guards p l t m h j
}
let ctx_move (#t:class_table) (#r #s:r_env) (#h #j:heap) (#g #z:s_env) (#m:method_scope{readonly_scope m})
 (#a:stmt) (w:config t g r h) (ht:stmt_typing t m g a z) (ev:eval_stmt t r h a OK s j) (p:palette) (ctx:unit{ctx_ok p r h}) : Lemma (ctx_ok p s j) =
 receiver_fixed ht ev; let i = get_this_exists_from_wf_r_config w in old_runtime ev i
let rec preserve_labels (#t:class_table) (#r #s:r_env) (#h #j:heap) (#g #z:s_env) (#m:method_scope{readonly_scope m})
 (#a:stmt) (w:config t g r h) (ht:stmt_typing t m g a z) (ev:eval_stmt t r h a OK s j)
 (#p:palette) (#l:paint) (gr:graph_ok p l t h) (env:vars_ok p l g r) (ctx:unit{ctx_ok p r h})
 : Tot (result p l t m h j z s) (decreases ev) =
 let pack = Mkresult #p #l #t #m #h #j #z #s in
 match ev with
 | Skip _ _ -> let TSkip _ = ht in pack l gr (fun _ -> ()) env (fun _ o _ _ -> o)
 | Local _ _ a _ ->
   let TLocal _ _ _ = ht in let _ = w.env_ok in
   pack l gr (fun _ -> ()) (fun x b i ->
     FStar.List.Tot.Properties.append_length r.vars [Null_a];
     if x = length r.vars then get_last r.vars Null_a
     else (get_old r.vars x Null_a; get_old g x a; env x b i)) (fun _ o _ _ -> o)
 | Assign _ _ x _ e v d ->
   let TAssign _ _ a et _ _ b sub = ht in
   expr_mark w gr env et d;
   qualified_type_subtype_q_subtype sub;
   (match v with Null_a -> () | Iot i -> tag_sub p (l i) a.sqtype b.sqtype);
   pack l gr (fun _ -> ()) (mark_update env x b v) (fun _ o _ _ -> o)
 | Write _ _ x f y i o _ v _ _ _ ->
   let TWrite _ _ a _ b _ _ d fd _ sf sub = ht in
   let (| _, u |) = wf_config_variable_typable w x a i in let _ = u.actual in
   env x a i;
   let next = write_graph gr i f o v d (field_inheritance_subtyping u.base fd)
     (fun k -> env y b k; qualified_type_subtype_q_subtype sub;
       tag_sub p (l k) b.sqtype (field_view m a.sqtype d).sqtype;
       tag_write p (l i) (l k) a.sqtype d.ftype.mutability) in
   pack l next (fun _ -> ()) env (fun k obj0 n guard0 ->
     if k = i && n = f then (protected_mut a.sqtype (sf_assignability_subtyping u.base sf) guard0; obj0)
     else other_slot h i f v k obj0 n)
 | New _ _ x b c xs i vs k ->
   let TNew _ _ a _ _ _ _ _ _ _ sub = ht in
   let next = create_graph w gr env ctx #m #z #x #c #b #xs ht i vs k in
   let keep:keeps l h (fresh p l h b) = fun _ -> () in
   qualified_type_subtype_q_subtype sub;
   tag_sub p (color p b) (bound_q b) a.sqtype;
   pack (fresh p l h b) next keep (mark_update (lift_env w env keep) x a (Iot (length h)))
     (fun k0 o _ _ -> get_old h k0 (fresh_obj k b c vs); o)
 | Call _ _ x n y xs i c d fd vs _ _ _ body v ->
   let TCall _ _ _ _ _ _ _ _ _ _ _ _ _ _ = ht in
   let sel,cfg = typed_call_target #t #h #r #g #z #m #x #n #y #xs w ht i fd vs in
   runtime_scope #t #h #r #g #z #m #x #n #y #xs w ht i fd;
   readonly_state_submethod d.msignature.mscope m;
   let entry = enter_env w gr env #m #z #x #n #y #xs ht i fd vs cfg in
   let Some o = gget h i in
   (if o.rt_type.rqtype = Imm_r then gr.frozen i o);
   let res = preserve_labels cfg sel.well_formed.typed body (lift_graph gr (l i)) entry () in
   let ret = call_env w gr env #m #z #x #n #y #xs ht i fd vs sel res.vars res.kept v in
   pack (down (l i) res.after) (lower_graph p (l i) res.graph) (fun k -> res.kept k) ret
     (fun k u f guard0 -> res.safe k u f (sub_guard d.msignature.mscope guard0))
 | Seq _ _ _ _ _ _ _ _ _ d e ->
   let TSeq _ _ _ _ _ u v = ht in
   let first = preserve_labels w u d gr env ctx in
   ctx_move w u d p ctx; heap_grows d;
   let last = preserve_labels (preservation_pico w u d) v e first.graph first.vars () in
   pack last.after last.graph (fun i -> first.kept i; last.kept i) last.vars
    (fun i o n gd -> first.kept i; last.safe i (first.safe i o n gd) n gd)
