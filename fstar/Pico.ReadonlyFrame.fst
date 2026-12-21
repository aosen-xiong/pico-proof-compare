module Pico.ReadonlyFrame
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

let readonly_field_write_preservation (#t:class_table) (#r #s:r_env) (#h #j:heap) (#g #z:s_env) (#m:method_scope{readonly_scope m})
 (#x #f #y:nat) (w:config t g r h) (ht:stmt_typing t m g (SFldWrite x f y) z)
 (ev:eval_stmt t r h (SFldWrite x f y) OK s j)
 (a:qualified_type{gget g x == Some a /\ a.sqtype == RO}) (i:nat{gget r.vars x == Some (Iot i)})
 (o:obj{gget h i == Some o}) (n:nat) (p:protected_field t o.rt_type.rctype n)
 : Tot (unchanged j i o n) =
 let Write _ _ _ _ _ _ _ _ v _ _ _ = ev in
 let TWrite _ _ _ _ _ _ _ _ _ _ sf _ = ht in
 let (| _, u |) = wf_config_variable_typable w x a i in
 let _ = u.actual in
 if n = f then (protected_mut #t #o.rt_type.rctype #f #m RO (sf_assignability_subtyping u.base sf) (ByField p); o)
 else other_slot h i f v i o n
let readonly_field_write_preservation_with_end (#t:class_table) (#r #s:r_env) (#h #j:heap) (#g #z:s_env) (#m:method_scope{readonly_scope m})
 (#x #f #y:nat) (w:config t g r h) (ht:stmt_typing t m g (SFldWrite x f y) z)
 (ev:eval_stmt t r h (SFldWrite x f y) OK s j)
 (a:qualified_type{gget g x == Some a /\ a.sqtype == RO}) (i:nat{gget r.vars x == Some (Iot i)})
 (o:obj{gget h i == Some o}) (n:nat) (p:protected_field t o.rt_type.rctype n)
 (d:obj{gget j i == Some d}) : Lemma (gget d.fields_map n == gget o.fields_map n) =
 let _ = readonly_field_write_preservation w ht ev a i o n p in ()
let callee_frame_respects_protected_set (#t:class_table) (#h:heap) (m:method_sig{no_mutable_roots m})
 (i:nat) (vs:list value) (w:config t (initial_env m) (frame i vs) h)
 : Tot (env_respects (initial_reachable h (frame i vs)) (initial_env m) (frame i vs)) =
 confinement_from_all_readonly_env w ()
let rec member_index (v:value) (vs:list value{mem v vs}) : Tot (x:nat{gget vs x == Some v}) (decreases vs) =
 let u::us = vs in if v = u then 0 else 1 + member_index v us
let reachable_locations_subset_reachable_from_method_frame (#h:heap) (i:nat) (vs:list value)
 (#k:nat{mem (Iot k) (Iot i::vs)}) (#l:nat) (path:reachable h k l)
 : Tot (initial_reachable h (frame i vs) l) = FromVar (member_index (Iot k) (Iot i::vs)) k path

noeq type safe_body (t:class_table) (h j:heap) (r:r_env) (m:method_scope) (p:method_def) = {
 target:d:method_def{no_mutable_roots d.msignature /\ readonly_scope d.msignature.mscope /\ scope_sub d.msignature.mscope m};
 refinement:refines t target.msignature p.msignature;
 owner_class:nat;
 method_ok:wf_method t owner_class target;
 entry:config t (initial_env target.msignature) r h;
 result_env:r_env;
 run:eval_stmt t r h target.mbody.mbody_stmt OK result_env j
}
let successful_typed_safe_call_body (#t:class_table) (#r #s:r_env) (#h #j:heap) (#g #z:s_env) (#m:method_scope{readonly_scope m})
 (#x #n #y:nat) (#xs:list var) (w:config t g r h) (ht:stmt_typing t m g (SCall x n y xs) z)
 (ev:eval_stmt t r h (SCall x n y xs) OK s j) (a:qualified_type{gget g y == Some a})
 (#p:method_def) (stat:find_method t n a.sctype p)
 (i:nat{gget r.vars y == Some (Iot i)}) (vs:list value{lookup_list r.vars xs == Some vs})
 : Tot (safe_body t h j (frame i vs) m p) =
 let Call _ _ _ _ _ _ _ _ d fd _ _ u _ body _ = ev in
 let sel,cfg = typed_call_target w ht i fd vs in
 runtime_scope w ht i fd;
 typed_safe_call_runtime_no_mutable_roots w ht i fd;
 readonly_state_submethod d.msignature.mscope m;
 {target=d;refinement=runtime_call_signature_refines w y a i fd stat;owner_class=sel.owner;
  method_ok=sel.well_formed;entry=cfg;result_env=u;run=body}
