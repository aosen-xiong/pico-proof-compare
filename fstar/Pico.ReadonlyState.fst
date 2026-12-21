module Pico.ReadonlyState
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
open Pico.LabelProof

let initial:palette = {lo=0;hi=1;orig=0;arc=(fun x y -> x == 1 ==> y == 1);valid=(fun _ -> ())}
let zero:paint = fun _ -> 0
let statement_guard (#t:class_table) (#r #s:r_env) (#h #j:heap) (#g #z:s_env) (#m:method_scope{readonly_scope m})
 (#a:stmt) (w:config t g r h) (ht:stmt_typing t m g a z) (ev:eval_stmt t r h a OK s j)
 (conf:env_respects (initial_reachable h r) g r) (i:nat) (o:obj{gget h i == Some o}) (f:nat) (gd:guard t o.rt_type.rctype f m)
 : Tot (unchanged j i o f) =
 let gr:graph_ok initial zero t h = {frozen=(fun _ _ -> ());edge=(fun _ _ _ d _ _ ->
    match d.ftype.mutability with Mut_f | Imm_f | RDM_f | RO_f -> ())} in
 let vars:vars_ok initial zero g r = fun x a k ->
   wf_config_value_dom w x k; conf x a k (FromVar x k (Self k)) in
 (preserve_labels w ht ev gr vars ()).safe i o f gd
let call_guard (#t:class_table) (#r #s:r_env) (#h #j:heap) (#g #z:s_env) (#m:method_scope{readonly_scope m})
 (#x #n #y:nat) (#xs:list nat) (w:config t g r h) (ht:stmt_typing t m g (SCall x n y xs) z) (ev:eval_stmt t r h (SCall x n y xs) OK s j)
 (b:qualified_type{gget g y == Some b}) (#d:method_def) (stat:find_method t n b.sctype d)
 (l:nat{gget r.vars y == Some (Iot l)}) (vs:list value{lookup_list r.vars xs == Some vs})
 (i:nat) (o:obj{gget h i == Some o}) (f:nat) (gd:guard t o.rt_type.rctype f m)
 : Tot (unchanged j i o f) =
 let u = successful_typed_safe_call_body w ht ev b stat l vs in
 let _ = u.target in
 let conf = callee_frame_respects_protected_set u.target.msignature l vs u.entry in
 statement_guard u.entry u.method_ok.typed u.run conf i o f (sub_guard u.target.msignature.mscope gd)

let readonly_state_statement_preservation (#t:class_table) (#r #s:r_env) (#h #j:heap) (#g #z:s_env) (#m:method_scope{readonly_scope m})
 (#a:stmt) (w:config t g r h) (ht:stmt_typing t m g a z) (ev:eval_stmt t r h a OK s j)
 (conf:env_respects (initial_reachable h r) g r) (i:nat) (o:obj{gget h i == Some o}) (f:nat) (reach:initial_reachable h r i) (u:obj{gget j i == Some u}) (pf:protected_field t o.rt_type.rctype f)
 : Lemma (gget o.fields_map f == gget u.fields_map f) =
 let _ = statement_guard w ht ev conf i o f (ByField pf) in ()
let readonly_state_preservation (#t:class_table) (#r #s:r_env) (#h #j:heap) (#g #z:s_env) (#m:method_scope{readonly_scope m})
 (#x #n #y:nat) (#xs:list nat) (w:config t g r h) (ht:stmt_typing t m g (SCall x n y xs) z) (ev:eval_stmt t r h (SCall x n y xs) OK s j)
 (b:qualified_type{gget g y == Some b}) (#d:method_def) (stat:find_method t n b.sctype d)
 (l:nat{gget r.vars y == Some (Iot l)}) (vs:list value{lookup_list r.vars xs == Some vs})
 (i:nat) (o:obj{gget h i == Some o}) (f:nat) (reach:initial_reachable h (frame l vs) i) (pf:protected_field t o.rt_type.rctype f)
 : Tot (unchanged j i o f) = call_guard w ht ev b stat l vs i o f (ByField pf)
let readonly_state_preservation_with_end (#t:class_table) (#r #s:r_env) (#h #j:heap) (#g #z:s_env) (#m:method_scope{readonly_scope m})
 (#x #n #y:nat) (#xs:list nat) (w:config t g r h) (ht:stmt_typing t m g (SCall x n y xs) z) (ev:eval_stmt t r h (SCall x n y xs) OK s j)
 (b:qualified_type{gget g y == Some b}) (#d:method_def) (stat:find_method t n b.sctype d)
 (l:nat{gget r.vars y == Some (Iot l)}) (vs:list value{lookup_list r.vars xs == Some vs})
 (i:nat) (o:obj{gget h i == Some o}) (f:nat) (reach:initial_reachable h (frame l vs) i) (u:obj{gget j i == Some u}) (pf:protected_field t o.rt_type.rctype f)
 : Lemma (gget o.fields_map f == gget u.fields_map f) =
 let _ = readonly_state_preservation w ht ev b stat l vs i o f reach pf in ()

let transitive_state_statement_preservation (#t:class_table) (#r #s:r_env) (#h #j:heap) (#g #z:s_env)
 (#a:stmt) (w:config t g r h) (ht:stmt_typing t TransitiveState g a z) (ev:eval_stmt t r h a OK s j)
 (conf:env_respects (initial_reachable h r) g r) (i:nat) (o:obj{gget h i == Some o}) (f:nat) (reach:initial_reachable h r i) (u:obj{gget j i == Some u})
 : Lemma (gget o.fields_map f == gget u.fields_map f) =
 let _ = statement_guard w ht ev conf i o f (ByScope ()) in ()
let transitive_state_preservation (#t:class_table) (#r #s:r_env) (#h #j:heap) (#g #z:s_env)
 (#x #n #y:nat) (#xs:list nat) (w:config t g r h) (ht:stmt_typing t TransitiveState g (SCall x n y xs) z) (ev:eval_stmt t r h (SCall x n y xs) OK s j)
 (b:qualified_type{gget g y == Some b}) (#d:method_def) (stat:find_method t n b.sctype d)
 (l:nat{gget r.vars y == Some (Iot l)}) (vs:list value{lookup_list r.vars xs == Some vs})
 (i:nat) (o:obj{gget h i == Some o}) (f:nat) (reach:initial_reachable h (frame l vs) i)
 : Tot (unchanged j i o f) = call_guard w ht ev b stat l vs i o f (ByScope ())
let transitive_state_preservation_with_end (#t:class_table) (#r #s:r_env) (#h #j:heap) (#g #z:s_env)
 (#x #n #y:nat) (#xs:list nat) (w:config t g r h) (ht:stmt_typing t TransitiveState g (SCall x n y xs) z) (ev:eval_stmt t r h (SCall x n y xs) OK s j)
 (b:qualified_type{gget g y == Some b}) (#d:method_def) (stat:find_method t n b.sctype d)
 (l:nat{gget r.vars y == Some (Iot l)}) (vs:list value{lookup_list r.vars xs == Some vs})
 (i:nat) (o:obj{gget h i == Some o}) (f:nat) (reach:initial_reachable h (frame l vs) i) (u:obj{gget j i == Some u})
 : Lemma (gget o.fields_map f == gget u.fields_map f) =
 let _ = transitive_state_preservation w ht ev b stat l vs i o f reach in ()
