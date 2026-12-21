module Pico.Soundness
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

let assignment_ok (m:method_scope) (r k:q_r) (a:q) (v:assignability) : Lemma
  (context_ok r a k /\ slot_view m a v == Assignable ==> vpa_assignability (runtime_q r) v =!= Final) = ()

let well_typed_field_write_no_mutation_exp (#t:class_table) (#r:r_env) (#h:heap) (#g #z:s_env) (#m:method_scope)
  (#x #f #y:nat) (w:config t g r h) (ht:stmt_typing t m g (SFldWrite x f y) z)
  (ev:eval_stmt t r h (SFldWrite x f y) MUTATIONEXP r h) : Lemma False =
  let TWrite _ _ a _ _ _ _ _ _ k sf _ = ht in
  let Write _ _ _ _ _ l o _ _ _ rf _ = ev in
  let i = get_this_exists_from_wf_r_config w in
  let p = receiver_mutability_exists_from_bound h i in
  let RefVal _ _ self = pairs_at (w.correspondence i p) x (Iot l) a in
  let _ = self.actual in
  sf_assignability_consistent_subtype w.table self.base rf sf;
  assignment_ok m o.rt_type.rqtype p a.sqtype k

let eval_growth (#t:class_table) (#r #s:r_env) (#h #j:heap) (#a:stmt) (#k:outcome)
  (ev:eval_stmt t r h a k s j) : Tot (grows h j) =
  heap_grows ev; {larger=(); old=(fun (i:nat{i < length h}) -> old_runtime ev i; assert (r_type h i == r_type j i))}

let post_call (#t:class_table) (#h:heap) (#r:r_env) (#g #z:s_env) (#m:method_scope)
  (#x #n #y:nat) (#xs:list var) (w:config t g r h) (ht:stmt_typing t m g (SCall x n y xs) z)
  (i:nat{gget r.vars y == Some (Iot i)}) (#c:nat{r_basetype h i == Some c}) (#d:method_def)
  (fd:find_method t n c d) (vs:list value{lookup_list r.vars xs == Some vs})
  (#s:r_env) (#j:heap) (run:eval_stmt t (frame i vs) h d.mbody.mbody_stmt OK s j)
  (v:value{gget s.vars d.mbody.mreturn == Some v})
  (sel:selected t c d) (post:config t sel.well_formed.output s j)
  : Tot (config t z (set_var r x v) j) =
  let TCall _ _ target _ a _ _ _ _ u stat ret _ _ = ht in
  let rel = runtime_call_signature_refines w y a i fd stat in
  let wf = sel.well_formed in
  wf_method_receiver_class wf;
  let gr = eval_growth run in
  let moved = grow_config w gr post.objects in
  receiver_fixed wf.typed run;
  let l = get_this_exists_from_wf_r_config post in
  let k = receiver_mutability_exists_from_bound j l in
  let result = pairs_at (post.correspondence l k) d.mbody.mreturn v wf.result_type in
  let val_ok = widen_value post.objects result wf.result_sub in
  gr.old i;
  config_update moved x target v (fun caller p ->
    let RefVal _ _ self = pairs_at (moved.correspondence caller p) y (Iot i) a in
    match val_ok with
    | NullVal _ -> NullVal target
    | RefVal n _ obj_ok ->
      let result_ok : wf_r_typable t j n target p =
        if readonly_scope m then
          refinement_preserves_call_result_readonly w.table post.objects self rel sel.path obj_ok ret
        else refinement_preserves_call_result_abstract w.table post.objects self rel sel.path obj_ok ret in
      RefVal n target result_ok)

let rec preservation_pico (#t:class_table) (#r #s:r_env) (#h #j:heap) (#g #z:s_env) (#m:method_scope)
  (#a:stmt) (w:config t g r h) (ht:stmt_typing t m g a z) (ev:eval_stmt t r h a OK s j)
  : Tot (config t z s j) (decreases ev) =
  match ev with
  | Skip _ _ -> preservation_skip ht w
  | Local _ _ b x -> preservation_local_ok #t #r #s #h #j #g #z #m #b #x w ht ev
  | Assign _ _ x _ e _ _ -> preservation_varass_ok #t #r #s #h #j #g #z #m #e #x w ht ev
  | Write _ _ x f y _ _ _ _ _ _ _ -> preservation_fldwrite_ok #t #r #s #h #j #g #z #m #x #f #y w ht ev
  | New _ _ x b c ys _ _ _ -> preservation_new_ok #t #r #s #h #j #g #z #m #x #c #b #ys w ht ev
  | Call _ _ x n y xs i _ _ fd vs _ _ _ body v ->
    let sel,cfg = typed_call_target #t #h #r #g #z #m #x #n #y #xs w ht i fd vs in
    let post = preservation_pico cfg sel.well_formed.typed body in
    post_call #t #h #r #g #z #m #x #n #y #xs w ht i fd vs body v sel post
  | Seq _ _ _ _ _ _ _ _ _ d e ->
    let TSeq _ _ _ _ _ u v = ht in preservation_pico (preservation_pico w u d) v e

let rec well_typed_no_mutation_exp (#t:class_table) (#r #s:r_env) (#h #j:heap) (#g #z:s_env) (#m:method_scope)
  (#a:stmt) (w:config t g r h) (ht:stmt_typing t m g a z) (ev:eval_stmt t r h a MUTATIONEXP s j)
  : Lemma False (decreases ev) =
  match ev with
  | Write _ _ x f y _ _ _ _ _ _ _ -> well_typed_field_write_no_mutation_exp #t #r #h #g #z #m #x #f #y w ht ev
  | Call _ _ x n y xs i _ _ fd vs _ _ _ body _ ->
    let sel,cfg = typed_call_target #t #h #r #g #z #m #x #n #y #xs w ht i fd vs in
    well_typed_no_mutation_exp cfg sel.well_formed.typed body
  | Seq _ _ _ _ _ _ _ _ _ d e ->
    let TSeq _ _ _ _ _ u v = ht in well_typed_no_mutation_exp (preservation_pico w u d) v e
  | Stop _ _ _ _ _ _ _ d ->
    let TSeq _ _ _ _ _ u _ = ht in well_typed_no_mutation_exp w u d
