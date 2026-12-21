module Pico.LabelHeap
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

let arg_mark (#p:palette) (#l:paint) (#r:r_env) (#g:s_env) (env:vars_ok p l g r)
 (xs:list nat) (vs:list value{lookup_list r.vars xs == Some vs}) (ts:s_env{lookup_list g xs == Some ts})
 (n:nat) (a:qualified_type{gget ts n == Some a}) (j:nat{gget vs n == Some (Iot j)})
 : Lemma (tag p a.sqtype (l j)) =
 let x = lookup_index g xs ts n a in let _ = lookup_index r.vars xs vs n (Iot j) in env x a j
let write_graph (#p:palette) (#l:paint) (#t:class_table) (#h:heap)
 (gr:graph_ok p l t h) (x f:nat) (o:obj{gget h x == Some o}) (v:value)
 (d:field_def) (fd:field_lookup t o.rt_type.rctype f d)
 (ok:(j:nat{v == Iot j} -> Lemma (link p (l x) (l j) d.ftype.mutability)))
 : Tot (graph_ok p l t (update_field h x f v)) =
 let u = set_fields_map o (update o.fields_map f v) in
 Mkgraph_ok #p #l #t #(update_field h x f v)
  (fun i a -> if i = x then (update_same h x u; gr.frozen x o) else (update_diff h x i u; gr.frozen i a))
  (fun i a n b e j ->
    if i <> x then (update_diff h x i u; gr.edge i a n b e j) else
    (update_same h x u;
     if n = f then (update_same o.fields_map f v; field_lookup_deterministic_rel fd e; ok j)
     else (update_diff o.fields_map f n v; gr.edge i o n b e j)))
let fresh (p:palette) (l:paint) (h:heap) (b:q_c) : paint =
 fun i -> if i = length h then color p b else l i
let create_graph (#p:palette) (#l:paint) (#t:class_table) (#h:heap) (#r:r_env) (#g:s_env)
 (w:config t g r h) (gr:graph_ok p l t h) (env:vars_ok p l g r) (ctx:unit{ctx_ok p r h})
 (#m:method_scope) (#z:s_env) (#x #c:nat) (#b:q_c) (#xs:list nat)
 (ht:stmt_typing t m g (SNew x b c xs) z)
 (i:nat{gget r.vars 0 == Some (Iot i)}) (vs:list value{lookup_list r.vars xs == Some vs})
 (k:q_r{r_muttype h i == Some k})
 : Tot (graph_ok p (fresh p l h b) t (h @ [fresh_obj k b c vs])) =
 let TNew _ _ _ _ ts _ _ _ u args _ = ht in
 constructor_sig_lookup_dom t c u;
 let ctor = constructor_lookup_wf w.table c u in
 let self = get_this_exists_from_wf_r_config w in get_this_var_mapping_runtime_getVal r self;
 let o = fresh_obj k b c vs in
 FStar.List.Tot.Properties.append_length h [o];
 Mkgraph_ok #p #(fresh p l h b) #t #(h @ [o])
  (fun y a -> if y = length h then (get_last h o; assert (k == Imm_r ==> p.orig == p.lo))
              else (get_old h y o; gr.frozen y a))
  (fun y a n d fd j ->
    if y <> length h then
      (get_old h y o; wf_raw_edge_target_dom w.objects #y #j {source=a;index=n}; gr.edge y a n d fd j)
    else
      (get_last h o;
       let Lookup fs layout = fd in collect_fields_deterministic_rel ctor.layout layout;
       let (| v, sub |) = left_at ctor.params_ok n d in
       get_adapt u.cparams b n v;
       let (| q0, arg |) = left_at args n (adapt b v) in
       arg_mark env xs vs ts n q0 j;
       wf_config_value_dom w (lookup_index r.vars xs vs n (Iot j)) j;
       qualified_type_subtype_q_subtype sub; qualified_type_subtype_q_subtype arg;
       init_link p b u.cqualifier q0 v d (l j)))
