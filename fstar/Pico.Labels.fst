module Pico.Labels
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

type paint = nat -> Tot nat
noeq type palette = {
 lo:nat; hi:nat; orig:nat;
 arc:nat -> nat -> Tot prop;
 valid:x:nat -> Lemma (arc x x /\ arc lo x /\ (arc hi x ==> x == hi) /\ arc orig hi)
}
let lower (i x:nat) : nat = if x = 0 then i else x-1
let enter (p:palette) (i:nat) : palette =
 {lo=p.lo+1;hi=0;orig=i+1;arc=(fun x y -> p.arc (lower i x) (lower i y) /\ (x == 0 ==> y == 0));
  valid=(fun x -> p.valid (lower i x); p.valid i)}
let lift (l:paint) : paint = fun i -> l i + 1
let down (i:nat) (l:paint) : paint = fun n -> lower i (l n)
let tag (p:palette) (a:q) (x:nat) : prop =
 match a with Mut -> x == p.hi | Imm -> x == p.lo | RDM -> x == p.orig | RO | Lost -> True | Bot -> False
let link (p:palette) (x y:nat) (a:q_f) : prop =
 match a with Mut_f -> p.arc x y | Imm_f -> y == p.lo | RDM_f -> y == x | RO_f -> True
let marked (p:palette) (l:paint) (v:value) (a:qualified_type) : prop =
 match v with Null_a -> True | Iot i -> tag p a.sqtype (l i)
let vars_ok (p:palette) (l:paint) (g:s_env) (r:r_env) =
 x:nat -> a:qualified_type{gget g x == Some a} -> i:nat{gget r.vars x == Some (Iot i)} -> Lemma (tag p a.sqtype (l i))
noeq type graph_ok (p:palette) (l:paint) (t:class_table) (h:heap) = {
 frozen:i:nat -> o:obj{gget h i == Some o /\ o.rt_type.rqtype == Imm_r} -> Lemma (l i == p.lo);
 edge:i:nat -> o:obj{gget h i == Some o} -> n:nat -> d:field_def ->
      field_lookup t o.rt_type.rctype n d -> j:nat{gget o.fields_map n == Some (Iot j)} ->
      Lemma (link p (l i) (l j) d.ftype.mutability)
}
let ctx_ok (p:palette) (r:r_env) (h:heap) : prop =
 forall (i:nat). this_loc r.vars == Some i /\ r_muttype h i == Some Imm_r ==> p.orig == p.lo
let keeps (l:paint) (h:heap) (u:paint) = i:nat{i < length h} -> Lemma (u i == l i)
let guards (p:palette) (l:paint) (t:class_table) (m:method_scope) (h j:heap) =
 i:nat{l i <> p.hi} -> o:obj{gget h i == Some o} -> n:nat -> guard t o.rt_type.rctype n m -> Tot (unchanged j i o n)
let lift_graph (#p:palette) (#l:paint) (#t:class_table) (#h:heap) (w:graph_ok p l t h) (x:nat)
 : Tot (graph_ok (enter p x) (lift l) t h) =
 Mkgraph_ok #(enter p x) #(lift l) #t #h (fun i o -> w.frozen i o) (fun i o n d f j -> w.edge i o n d f j; match d.ftype.mutability with Mut_f | RO_f | Imm_f | RDM_f -> ())
let lower_graph (p:palette) (x:nat) (#l:paint) (#t:class_table) (#h:heap) (w:graph_ok (enter p x) l t h)
 : Tot (graph_ok p (down x l) t h) =
 Mkgraph_ok #p #(down x l) #t #h (fun i o -> w.frozen i o) (fun i o n d f j -> w.edge i o n d f j; match d.ftype.mutability with Mut_f | RO_f | Imm_f | RDM_f -> ())
let tag_sub (p:palette) (x:nat) (a b:q) : Lemma (tag p a x /\ qsub a b ==> tag p b x /\ b <> Lost) = ()
let tag_read (p:palette) (x y:nat) (a:q) (d:q_f)
 : Lemma (tag p a x /\ link p x y d ==> tag p (vpa_mutability_stype_fld_readonly_state a d) y) =
 p.valid y
let tag_write (p:palette) (x y:nat) (a:q) (d:q_f)
 : Lemma (let b = vpa_mutability_stype_fld_readonly_state a d in tag p a x /\ tag p b y /\ b <> Lost ==> link p x y d) =
 p.valid x; p.valid y



let lift_env (#p:palette) (#l:paint) (#t:class_table) (#h:heap) (#r:r_env) (#g:s_env)
 (w:config t g r h) (env:vars_ok p l g r) (#u:paint) (keep:keeps l h u) : Tot (vars_ok p u g r) =
 fun x a i -> wf_config_value_dom w x i; keep i; env x a i
let mark_update (#p:palette) (#l:paint) (#r:r_env) (#g:s_env)
 (env:vars_ok p l g r) (x:nat) (a:qualified_type{gget g x == Some a}) (v:value{marked p l v a})
 : Tot (vars_ok p l g (set_var r x v)) =
 fun y b i -> if x = y then update_same r.vars x v else (update_diff r.vars x y v; env y b i)
let expr_mark (#p:palette) (#l:paint) (#t:class_table) (#h:heap) (#r:r_env) (#g:s_env)
 (w:config t g r h) (gr:graph_ok p l t h) (env:vars_ok p l g r)
 (#m:method_scope{readonly_scope m}) (#e:expr) (#a:qualified_type) (#v:value)
 (et:expr_has_type t g m e a) (ev:eval_expr t r h e v OK r h)
 : Lemma (marked p l v a) =
 match v with
 | Null_a -> ()
 | Iot j -> match ev with
   | VarE x _ -> let TVar _ _ = et in env x a j
   | ReadE x i o n _ ->
     let TField _ b _ f fd = et in
     let (| _, u |) = wf_config_variable_typable w x b i in let _ = u.actual in
     env x b i; gr.edge i o n f (field_inheritance_subtyping u.base fd) j;
     tag_read p (l i) (l j) b.sqtype f.ftype.mutability
let color (p:palette) (b:q_c) = match b with Mut_c -> p.hi | Imm_c -> p.lo | RDM_c -> p.orig
let init_link (p:palette) (b d:q_c) (a u:qualified_type) (f:field_def) (y:nat)
 : Lemma (requires vpa_mutability_bound (bound_q b) d == bound_q b /\ tag p a.sqtype y /\
           qsub a.sqtype (adapt b u).sqtype /\ qsub (adapt d u).sqtype (init_type d f).sqtype)
         (ensures link p (color p b) y f.ftype.mutability) =
 p.valid y; p.valid (color p b);
 match b with Mut_c | Imm_c | RDM_c -> ()
let rec left_at (#a #b:Type0) (#rel:a -> b -> Type0) (#xs:list a) (#ys:list b)
 (w:pairs rel xs ys) (n:nat) (v:b{gget ys n == Some v})
 : Tot (x:a{gget xs n == Some x} & rel x v) (decreases w) =
 let PCons #_ #_ #_ #u #_ #_ #_ hd tl = w in if n = 0 then (| u, hd |) else left_at tl (n-1) v
let rec get_adapt (ps:s_env) (b:q_c) (n:nat) (v:qualified_type{gget ps n == Some v})
 : Lemma (gget (map (adapt b) ps) n == Some (adapt b v)) (decreases ps) =
 let _::us = ps in if n = 0 then () else get_adapt us b (n-1) v
