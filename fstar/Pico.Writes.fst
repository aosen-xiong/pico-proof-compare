module Pico.Writes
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

let wf_config_variable_typable (#t:class_table) (#r:r_env) (#h:heap) (#g:s_env)
  (w:config t g r h) (x:nat) (a:qualified_type{gget g x == Some a}) (i:nat{gget r.vars x == Some (Iot i)})
  : Tot (k:q_r & wf_r_typable t h i a k) =
  let l = get_this_exists_from_wf_r_config w in
  let k = receiver_mutability_exists_from_bound h l in
  let RefVal _ _ v = pairs_at (w.correspondence l k) x (Iot i) a in (| k,v |)
let concrete_assignability_field_write_requires_mutable_receiver (#t:class_table) (#g #z:s_env)
  (#m:method_scope{strict_scope m}) (#x #f #y:nat) (ht:stmt_typing t m g (SFldWrite x f y) z)
  : Tot (a:qualified_type{gget g x == Some a /\ a.sqtype == Mut}) =
  let TWrite _ _ a _ _ _ _ _ _ _ _ _ = ht in a
let transitive_state_field_write_requires_mutable_receiver (#t:class_table) (#g #z:s_env)
  (#x #f #y:nat) (ht:stmt_typing t TransitiveState g (SFldWrite x f y) z)
  : Tot (a:qualified_type{gget g x == Some a /\ a.sqtype == Mut}) =
  concrete_assignability_field_write_requires_mutable_receiver ht
let concrete_assignability_write_cannot_target_immutable (#t:class_table) (#g #z:s_env) (#h:heap) (#r:r_env)
  (#m:method_scope{strict_scope m}) (#x #f #y:nat) (w:config t g r h) (ht:stmt_typing t m g (SFldWrite x f y) z)
  (i:nat{gget r.vars x == Some (Iot i)}) (o:obj{gget h i == Some o /\ o.rt_type.rqtype == Imm_r})
  : Lemma False =
  let a = concrete_assignability_field_write_requires_mutable_receiver ht in
  let (| _, v |) = wf_config_variable_typable w x a i in let _ = v.actual in ()
let concrete_state_write_cannot_target_immutable (#t:class_table) (#g #z:s_env) (#h:heap) (#r:r_env)
  (#x #f #y:nat) (w:config t g r h) (ht:stmt_typing t ConcreteState g (SFldWrite x f y) z)
  (i:nat{gget r.vars x == Some (Iot i)}) (o:obj{gget h i == Some o /\ o.rt_type.rqtype == Imm_r})
  : Lemma False = concrete_assignability_write_cannot_target_immutable w ht i o
let transitive_state_write_cannot_target_immutable (#t:class_table) (#g #z:s_env) (#h:heap) (#r:r_env)
  (#x #f #y:nat) (w:config t g r h) (ht:stmt_typing t TransitiveState g (SFldWrite x f y) z)
  (i:nat{gget r.vars x == Some (Iot i)}) (o:obj{gget h i == Some o /\ o.rt_type.rqtype == Imm_r})
  : Lemma False = concrete_assignability_write_cannot_target_immutable w ht i o

let allocation_then_skip_executes (t:class_table) (r:r_env) (h:heap) (x:nat) (b:q_c) (c:nat) (xs:list var)
  (i:nat{gget r.vars 0 == Some (Iot i)}) (vs:list value{lookup_list r.vars xs == Some vs})
  (k:q_r{r_muttype h i == Some k})
  : Tot (eval_stmt t r h (SSeq (SNew x b c xs) SSkip) OK (set_var r x (Iot (length h))) (h @ [fresh_obj k b c vs])) =
  let s = set_var r x (Iot (length h)) in let j = h @ [fresh_obj k b c vs] in
  Seq r h (SNew x b c xs) SSkip s j OK s j (New r h x b c xs i vs k) (Skip s j)
let field_write_npe_executes (t:class_table) (r:r_env) (h:heap) (x:nat{gget r.vars x == Some Null_a}) (f y:nat)
  : Tot (eval_stmt t r h (SFldWrite x f y) NPE r h) = WriteNull r h x f y
let sequence_propagates_npe (#t:class_table) (#r #s:r_env) (#h #j:heap) (#a:stmt) (b:stmt)
  (ev:eval_stmt t r h a NPE s j) : Tot (eval_stmt t r h (SSeq a b) NPE s j) = Stop r h a b s j NPE ev
let field_write_mutation_exception_executes (#t:class_table) (r:r_env) (h:heap) (x f y:nat)
  (i:nat{gget r.vars x == Some (Iot i)}) (o:obj{gget h i == Some o})
  (old:value{gget o.fields_map f == Some old}) (v:value{gget r.vars y == Some v})
  (a:assignability{vpa_assignability (runtime_q o.rt_type.rqtype) a == Final})
  (sf:sf_assignability_rel t o.rt_type.rctype f a)
  : Tot (eval_stmt t r h (SFldWrite x f y) MUTATIONEXP r h) = Write r h x f y i o old v a sf Final
let sequence_propagates_mutation_exception (#t:class_table) (#r #s:r_env) (#h #j:heap) (#a:stmt) (b:stmt)
  (ev:eval_stmt t r h a MUTATIONEXP s j) : Tot (eval_stmt t r h (SSeq a b) MUTATIONEXP s j) =
  Stop r h a b s j MUTATIONEXP ev
