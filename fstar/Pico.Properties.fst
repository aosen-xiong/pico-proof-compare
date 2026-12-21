module Pico.Properties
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

let method_body_well_typed_by_find (#t:class_table) (w:wf_class_table t)
  (#c:nat{c < length t}) (#n:nat) (#d:method_def) (x:find_method t n c d)
  : Tot (g:s_env & stmt_typing t d.msignature.mscope (initial_env d.msignature) d.mbody.mbody_stmt g) =
  let u = (method_lookup_in_wellformed_inherited w x).well_formed in
  (| u.output, u.typed |)
let wf_method_sig_types (#t:class_table) (#c:nat) (#d:method_def) (w:wf_method t c d)
  : Lemma (wf_type t d.msignature.mreceiver /\ all (wf_type t) d.msignature.mparams) =
  stmt_typing_wf_env w.typed
let method_sig_wf_receiver_by_find (#t:class_table) (w:wf_class_table t)
  (#c:nat{c < length t}) (#n:nat) (#d:method_def) (x:find_method t n c d)
  : Lemma (wf_type t d.msignature.mreceiver) =
  wf_method_sig_types (method_lookup_in_wellformed_inherited w x).well_formed
let method_sig_wf_parameters_by_find (#t:class_table) (w:wf_class_table t)
  (#c:nat{c < length t}) (#n:nat) (#d:method_def) (x:find_method t n c d)
  : Lemma (all (wf_type t) d.msignature.mparams) =
  wf_method_sig_types (method_lookup_in_wellformed_inherited w x).well_formed

let constructor_lookup_wf (#t:class_table) (w:wf_class_table t) (c:nat{c < length t})
  (k:constructor_sig{constructor_sig_lookup t c == Some k}) : Tot (wf_constructor t c k) =
  let Some d = gget t c in
  find_class_cname_consistent w c d;
  match w.at_class c d with
  | ObjectClass _ f -> {ctor_ok=(); slots=[]; layout=f; params_ok=PNil}
  | OtherClass _ u _ _ _ -> u
let constructor_params_field_count (#t:class_table) (w:wf_class_table t) (#c:nat{c < length t})
  (d:constructor_def{constructor_def_lookup t c == Some d}) (k:constructor_sig{k == d.csignature})
  (#fs:list field_def) (p:collect_fields t c fs) : Lemma (length k.cparams == length fs) =
  let u = constructor_lookup_wf w c k in collect_fields_deterministic_rel u.layout p

let eval_stmt_preserves_heap_domain_simple (#t:class_table) (#r #s:r_env) (#h #j:heap) (#a:stmt)
  (e:eval_stmt t r h a OK s j) : Lemma (length h <= length j) = heap_grows e
let runtime_getObj_app_left (h:heap) (i:nat) (d u:obj)
  : Lemma (requires i < length h /\ gget h i == Some d) (ensures gget (h @ [u]) i == Some d) =
  heap_extension_preserves_objects h u i
let old_runtime (#t:class_table) (#r #s:r_env) (#h #j:heap) (#a:stmt) (#k:outcome)
  (e:eval_stmt t r h a k s j) (i:nat{i < length h}) : Lemma (r_type j i == r_type h i) =
  let Some o = gget h i in let _ = old_object e i o in ()
let eval_stmt_preserves_r_type (#t:class_table) (#r #s:r_env) (#h #j:heap) (#a:stmt)
  (e:eval_stmt t r h a OK s j) (i:nat{i < length h}) (q:runtime_type)
  : Lemma (r_type h i == Some q ==> r_type j i == Some q) = old_runtime e i
let eval_stmt_preserves_r_muttype (#t:class_table) (#r #s:r_env) (#h #j:heap) (#a:stmt)
  (e:eval_stmt t r h a OK s j) (i:nat{i < length h}) (q:q_r)
  : Lemma (r_muttype h i == Some q ==> r_muttype j i == Some q) = old_runtime e i
let eval_stmt_preserves_r_muttype_backwards (#t:class_table) (#r #s:r_env) (#h #j:heap) (#a:stmt)
  (e:eval_stmt t r h a OK s j) (i:nat{i < length h}) (q:q_r)
  : Lemma (r_muttype j i == Some q ==> r_muttype h i == Some q) = old_runtime e i
let r_basetype_in_dom (#t:class_table) (#h:heap) (wh:wf_heap t h) (i c:nat)
  : Lemma (requires r_basetype h i == Some c) (ensures c < length t) =
  let _ = (wh i).item in ()
let sq_vpa_tt_eq_qq_abstract_state (a b:qualified_type) : Lemma
  ((vpa_mutability_tt_abstract_state a b).sqtype == vpa_mutability_qq_abstract_state a.sqtype b.sqtype) = ()
let sq_vpa_tt_eq_qq_readonly_state (a b:qualified_type) : Lemma
  ((vpa_mutability_tt_readonly_state a b).sqtype == vpa_mutability_qq_readonly_state a.sqtype b.sqtype) = ()

let collect_fields_consistent_through_runtime_static (#t:class_table) (_:wf_class_table t)
  (#c #d:nat) (#xs #ys:list field_def) (s:base_subtype t c d) (u:collect_fields t c xs) (v:collect_fields t d ys)
  (i:nat) (a:field_def{gget xs i == Some a}) (b:field_def{gget ys i == Some b}) : Lemma (a == b) =
  field_lookup_deterministic_rel #t #c #i #a #b (Lookup xs u) (field_inheritance_subtyping s (Lookup ys v))
let sf_assignability_consistent_subtype (#t:class_table) (_:wf_class_table t) (#c #d #i:nat)
  (#a #b:assignability) (s:base_subtype t c d) (x:sf_assignability_rel t c i a) (y:sf_assignability_rel t d i b)
  : Lemma (a == b) = sf_assignability_deterministic_rel x (sf_assignability_subtyping s y)

let correspondence_to_typable (t:class_table) (g:s_env) (r:r_env) (h:heap)
  (l:nat{this_loc r.vars == Some l}) (k:q_r{r_muttype h l == Some k})
  (corr:(n:nat{n < length g} -> b:qualified_type{gget g n == Some b} ->
    Tot (v:value{gget r.vars n == Some v} & typed_value t h k v b)))
  (i:nat{i < length g}) (a:qualified_type{gget g i == Some a}) (j:nat{gget r.vars i == Some (Iot j)})
  : Tot (wf_r_typable t h j a k) =
  let (| _, RefVal _ _ u |) = corr i a in u

let rec forall2_from_nth (#a #b:Type0) (p:a -> b -> prop) (xs:list a) (ys:list b)
  : Lemma (requires length xs == length ys /\ (forall (i:nat) x y. i < length xs /\
             gget xs i == Some x /\ gget ys i == Some y ==> p x y))
          (ensures all2 p xs ys) (decreases xs) =
  match xs,ys with
  | [],[] -> ()
  | x::us,y::vs ->
    assert (gget xs 0 == Some x /\ gget ys 0 == Some y);
    assert (forall (i:nat). gget xs (i+1) == gget us i /\ gget ys (i+1) == gget vs i);
    forall2_from_nth p us vs

let get_this_var_mapping_update_nonzero (xs:list value) (x:nat{x <> 0}) (v:value)
  : Lemma (this_loc (update xs x v) == this_loc xs) = match xs with [] | _::_ -> ()
let get_this_var_mapping_update_vars_nonzero (r:r_env) (x:nat{x <> 0}) (v:value)
  : Lemma (this_loc (set_var r x v).vars == this_loc r.vars) = get_this_var_mapping_update_nonzero r.vars x v
let rec receiver_fixed (#t:class_table) (#r #s:r_env) (#h #j:heap) (#a:stmt) (#g #z:s_env) (#m:method_scope)
  (ht:stmt_typing t m g a z) (ev:eval_stmt t r h a OK s j)
  : Lemma (this_loc r.vars == this_loc s.vars) (decreases ev) =
  match ev with
  | Local _ _ _ _ -> get_this_var_mapping_app_null_last r.vars
  | Assign _ _ x _ _ v _ ->
    let TAssign _ _ _ _ _ _ _ _ = ht in get_this_var_mapping_update_vars_nonzero r x v
  | New _ _ x _ _ _ _ _ _ ->
    let TNew _ _ _ _ _ _ _ _ _ _ _ = ht in get_this_var_mapping_update_vars_nonzero r x (Iot (length h))
  | Call _ _ x _ _ _ _ _ _ _ _ _ _ _ _ v ->
    let TCall _ _ _ _ _ _ _ _ _ _ _ _ _ _ = ht in get_this_var_mapping_update_vars_nonzero r x v
  | Seq _ _ _ _ _ _ _ _ _ d e ->
    let TSeq _ _ _ _ _ u v = ht in receiver_fixed u d; receiver_fixed v e
  | _ -> ()

let eval_stmt_preserves_receiver_addr_typed (#t:class_table) (#r #s:r_env) (#h #j:heap) (#a:stmt) (#g #z:s_env) (#m:method_scope)
  (ht:stmt_typing t m g a z) (ev:eval_stmt t r h a OK s j) (i:nat)
  : Lemma (this_loc r.vars == Some i ==> this_loc s.vars == Some i) = receiver_fixed ht ev
let eval_stmt_preserves_receiver_addr_typed_backwards (#t:class_table) (#r #s:r_env) (#h #j:heap) (#a:stmt) (#g #z:s_env) (#m:method_scope)
  (_:config t g r h) (ht:stmt_typing t m g a z) (ev:eval_stmt t r h a OK s j) (i:nat)
  : Lemma (this_loc s.vars == Some i ==> this_loc r.vars == Some i) = receiver_fixed ht ev
let eval_stmt_preserves_receiver_addr_mapping_eq (#t:class_table) (#r #s:r_env) (#h #j:heap) (#a:stmt) (#g #z:s_env) (#m:method_scope)
  (_:config t g r h) (ht:stmt_typing t m g a z) (ev:eval_stmt t r h a OK s j)
  : Lemma (this_loc s.vars == this_loc r.vars) = receiver_fixed ht ev
let eval_stmt_preserves_receiver_addr_eq_loc' (#t:class_table) (#r #s:r_env) (#h #j:heap) (#a:stmt) (#g #z:s_env) (#m:method_scope)
  (_:config t g r h) (ht:stmt_typing t m g a z) (ev:eval_stmt t r h a OK s j) (i l:nat)
  : Lemma (this_loc r.vars == Some i /\ this_loc s.vars == Some l ==> i == l) = receiver_fixed ht ev

let preservation_skip (#t:class_table) (#r:r_env) (#h:heap) (#g #z:s_env) (#m:method_scope)
  (ht:stmt_typing t m g SSkip z) (w:config t g r h) : Tot (config t z r h) = let TSkip _ = ht in w
let rec all_snoc (#a:Type0) (p:a -> prop) (xs:list a) (v:a)
  : Lemma (requires all p xs /\ p v) (ensures all p (xs @ [v])) (decreases xs) =
  match xs with [] -> () | _::ys -> all_snoc p ys v
let rec pairs_snoc (#a #b:Type0) (#p:a -> b -> Type0) (#xs:list a) (#ys:list b)
  (w:pairs p xs ys) (#x:a) (#y:b) (u:p x y) : Tot (pairs p (xs @ [x]) (ys @ [y])) (decreases w) =
  match w with PNil -> PCons u PNil | PCons v tail -> PCons v (pairs_snoc tail u)
let preservation_local_ok (#t:class_table) (#r #s:r_env) (#h #j:heap) (#g #z:s_env) (#m:method_scope)
  (#a:qualified_type) (#x:nat) (w:config t g r h) (ht:stmt_typing t m g (SLocal a x) z)
  (ev:eval_stmt t r h (SLocal a x) OK s j) : Tot (config t z s j) =
  let TLocal _ _ _ = ht in let Local _ _ _ _ = ev in
  let _ = w.env_ok in
  all_snoc (wf_type t) g a;
  all_snoc (valid_value h) r.vars Null_a;
  append_length g [a]; append_length r.vars [Null_a];
  get_this_var_mapping_app_null_last r.vars;
  {table=w.table; objects=w.objects; env_ok=();
   correspondence=(fun i k -> pairs_snoc (w.correspondence i k) (NullVal a))}

let get_this_exists_from_wf_r_config (#t:class_table) (#r:r_env) (#h:heap) (#g:s_env) (w:config t g r h)
  : Tot (i:nat{this_loc r.vars == Some i /\ i < length h}) =
  let _ = w.env_ok in let Some i = this_loc r.vars in i
let receiver_mutability_exists_from_bound (h:heap) (i:nat{i < length h})
  : Tot (q:q_r{r_muttype h i == Some q}) = let Some u = gget h i in u.rt_type.rqtype
let receiver_mutability_exists_wf_renv (h:heap) (r:r_env{wf_renv r h}) (i:nat{this_loc r.vars == Some i})
  : Tot (q:q_r{r_muttype h i == Some q}) = receiver_mutability_exists_from_bound h i
let r_muttype_update_field_preserve (h:heap) (l f:nat) (v:value) (i:nat)
  : Lemma (r_muttype (update_field h l f v) i == r_muttype h i) =
  match gget h l with
  | None -> ()
  | Some d ->
    let u = set_fields_map d (update d.fields_map f v) in
    if i = l then update_same h l u else update_diff h l i u
let r_muttype_app_preserve_old (h:heap) (i:nat{i < length h}) (d:obj)
  : Lemma (r_muttype (h @ [d]) i == r_muttype h i) = heap_extension_preserves_objects h d i
let r_muttype_app_preserve_old_Some (h:heap) (i:nat{i < length h}) (d:obj) (k:q_r)
  : Lemma (r_muttype (h @ [d]) i == Some k ==> r_muttype h i == Some k) = r_muttype_app_preserve_old h i d

let rec lookup_index (#a:Type0) (g:list a) (xs:list nat) (ts:list a{lookup_list g xs == Some ts})
  (i:nat) (v:a{gget ts i == Some v})
  : Tot (j:nat{gget xs i == Some j /\ gget g j == Some v}) (decreases xs) =
  match xs,ts with x::ys,_::us -> if i = 0 then x else lookup_index g ys us (i-1) v
let static_getType_list_index_strong (g:s_env) (xs:list nat) (ts:s_env{lookup_list g xs == Some ts})
  (i j:nat) (v:qualified_type) : Lemma (requires gget xs i == Some j /\ gget ts i == Some v)
    (ensures gget g j == Some v) = let _ = lookup_index g xs ts i v in ()
let static_getType_list_nth_zs (g:s_env) (xs:list nat) (ts:s_env{lookup_list g xs == Some ts})
  (i:nat) (v:qualified_type{gget ts i == Some v})
  : Tot (j:nat{gget xs i == Some j /\ gget g j == Some v}) = lookup_index g xs ts i v
let runtime_lookup_list_nth_zs (r:r_env) (xs:list nat) (vs:list value{lookup_list r.vars xs == Some vs})
  (i:nat) (v:value{gget vs i == Some v})
  : Tot (j:nat{gget xs i == Some j /\ gget r.vars j == Some v}) = lookup_index r.vars xs vs i v

let runtime_value_base_subtype (#t:class_table) (#r:r_env) (#h:heap) (#g:s_env)
  (w:config t g r h) (y:nat) (a:qualified_type{gget g y == Some a})
  (i:nat{gget r.vars y == Some (Iot i)}) (e:nat{r_basetype h i == Some e})
  : Tot (base_subtype t e a.sctype) =
  let l = get_this_exists_from_wf_r_config w in
  let k = receiver_mutability_exists_from_bound h l in
  let RefVal _ _ u = pairs_at (w.correspondence l k) y (Iot i) a in
  let _ = u.actual in u.base

let runtime_call_signature_refines (#t:class_table) (#r:r_env) (#h:heap) (#g:s_env)
  (w:config t g r h) (y:nat) (a:qualified_type{gget g y == Some a})
  (i:nat{gget r.vars y == Some (Iot i)}) (#e:nat{r_basetype h i == Some e})
  (#n:nat) (#d #u:method_def) (x:find_method t n e d) (z:find_method t n a.sctype u)
  : Tot (refines t d.msignature u.msignature) =
  method_signature_refines_subtype w.table (runtime_value_base_subtype w y a i e) x z
let runtime_call_scope_eq (#t:class_table) (#r:r_env) (#h:heap) (#g:s_env)
  (w:config t g r h) (y:nat) (a:qualified_type{gget g y == Some a})
  (i:nat{gget r.vars y == Some (Iot i)}) (#e:nat{r_basetype h i == Some e})
  (#n:nat) (#d #u:method_def) (x:find_method t n e d) (z:find_method t n a.sctype u)
  : Lemma (d.msignature.mscope == u.msignature.mscope) =
  method_signature_refinement_scope_eq (runtime_call_signature_refines w y a i x z)

let rec pairs_update (#a #b:Type0) (#p:a -> b -> Type0) (#xs:list a) (#ys:list b)
  (w:pairs p xs ys) (n:nat) (#x:a) (#y:b{gget ys n == Some y}) (v:p x y)
  : Tot (pairs p (update xs n x) ys) (decreases w) =
  match w with PCons head tail ->
    if n = 0 then PCons v tail else PCons head (pairs_update tail (n-1) v)
let widen_value (#t:class_table) (#h:heap) (#k:q_r) (#v:value) (#a #b:qualified_type)
  (wh:wf_heap t h) (u:typed_value t h k v a) (sub:qualified_subtype t a b)
  : Tot (typed_value t h k v b) =
  match u with NullVal _ -> NullVal b | RefVal i _ r -> RefVal i b (wf_r_typable_subtype wh r sub)
let valid_typed (#t:class_table) (#h:heap) (#k:q_r) (#v:value) (#a:qualified_type)
  (u:typed_value t h k v a) : Lemma (valid_value h v) =
  match u with NullVal _ -> () | RefVal _ _ r -> let _ = r.actual in ()
let config_update (#t:class_table) (#r:r_env) (#h:heap) (#g:s_env) (w:config t g r h)
  (x:nat{x <> 0}) (b:qualified_type{gget g x == Some b}) (v:value)
  (good:(i:nat{this_loc r.vars == Some i} -> k:q_r{r_muttype h i == Some k} -> Tot (typed_value t h k v b)))
  : Tot (config t g (set_var r x v) h) =
  let _ = w.env_ok in
  let i = get_this_exists_from_wf_r_config w in
  valid_typed (good i (receiver_mutability_exists_from_bound h i));
  forall_update (valid_value h) r.vars x v;
  get_this_var_mapping_update_vars_nonzero r x v;
  {table=w.table; objects=w.objects; env_ok=();
   correspondence=(fun l k -> pairs_update (w.correspondence l k) x (good l k))}
let preservation_varass_ok (#t:class_table) (#r #s:r_env) (#h #j:heap) (#g #z:s_env) (#m:method_scope)
  (#e:expr) (#x:nat) (w:config t g r h) (ht:stmt_typing t m g (SVarAss x e) z)
  (ev:eval_stmt t r h (SVarAss x e) OK s j) : Tot (config t z s j) =
  let TAssign _ _ _ et _ _ b sub = ht in
  let Assign _ _ _ _ _ v run = ev in
  config_update w x b v (fun i k -> widen_value w.objects (expr_eval_preservation i k w et run) sub)

let agrees (k:q_r) (b:q_c) : prop = b == RDM_c \/ bound_q b == runtime_q k
let rec runtime_qualifier_agrees_with_super_bound (#t:class_table) (w:wf_class_table t)
  (#c #p:nat) (s:base_subtype t c p) (k:q_r{wf_rtypeuse t k c}) (b:q_c{class_bound t p == Some b})
  : Lemma (agrees k b) (decreases s) =
  match s with
  | BaseRefl _ -> ()
  | BaseTrans #_ #_ #d #_ l r ->
    base_subtype_domain l;
    let Some u = gget t d in
    runtime_qualifier_agrees_with_super_bound w l k u.signature.class_qualifier;
    assert (wf_rtypeuse t k d);
    runtime_qualifier_agrees_with_super_bound w r k b
  | BaseExtends _ _ ->
    let Some u = gget t c in
    let OtherClass _ _ _ fs _ = w.at_class c u in
    assert (parent_fields_ok t u p fs)

let heap_agrees (#t:class_table) (w:wf_class_table t) (#h:heap) (wh:wf_heap t h) (i:nat)
  (#c:nat{r_basetype h i == Some c}) (k:q_r{r_muttype h i == Some k})
  (#p:nat) (s:base_subtype t c p) (b:q_c{class_bound t p == Some b})
  : Lemma (agrees k b) =
  let _ = (wh i).item in runtime_qualifier_agrees_with_super_bound w s k b

let override_parameter_qualifier_typable (r k:q_r) (b:q_c) (p c:q) : Lemma
  (agrees k b /\ context_ok r p k /\ qsub (view b p) c ==> context_ok r c k) = ()
let override_return_qualifier_typable (r k:q_r) (b:q_c) (p c:q) : Lemma
  (agrees k b /\ context_ok r c k /\ qsub c (view b p) ==> context_ok r p k) = ()
let wf_r_typable_override_parameter (#t:class_table) (#h:heap) (#i:nat) (#k:q_r)
  (b:q_c{agrees k b}) (#p #c:qualified_type) (x:wf_r_typable t h i p k)
  (s:qualified_subtype t (adapt b p) c) : Tot (wf_r_typable t h i c k) =
  qualified_type_subtype_q_subtype s;
  override_parameter_qualifier_typable x.actual.rqtype k b p.sqtype c.sqtype;
  {actual=x.actual; base=BaseTrans x.base (qualified_type_subtype_base_subtype s)}
let wf_r_typable_override_return (#t:class_table) (#h:heap) (#i:nat) (#k:q_r)
  (b:q_c{agrees k b}) (#p #c:qualified_type) (x:wf_r_typable t h i c k)
  (s:qualified_subtype t c (adapt b p)) : Tot (wf_r_typable t h i p k) =
  qualified_type_subtype_q_subtype s;
  override_return_qualifier_typable x.actual.rqtype k b p.sqtype c.sqtype;
  let path = qualified_type_subtype_base_subtype s in
  let path2 : base_subtype t x.actual.rctype p.sctype = BaseTrans x.base path in
  let result : wf_r_typable t h i p k = {actual=x.actual; base=path2} in result

let rec refinement_preserves_return_typability (#t:class_table) (#h:heap) (#i #e:nat) (#k:q_r)
  (#a #u:method_sig) (w:refines t a u)
  (agree:(d:nat -> s:base_subtype t e d -> b:q_c{class_bound t d == Some b} -> Lemma (agrees k b)))
  (s:base_subtype t e a.mreceiver.sctype) (x:wf_r_typable t h i a.mret k)
  : Tot (wf_r_typable t h i u.mret k) (decreases w) =
  match w with
  | Same _ -> x
  | Step _ _ b _ cmp ->
    agree a.mreceiver.sctype s b;
    wf_r_typable_override_return b #u.mret x cmp.ret_sub
  | Chain l r ->
    base_subtype_domain s;
    let sub = BaseTrans s (method_signature_refinement_receiver_base l ()) in
    refinement_preserves_return_typability r agree sub (refinement_preserves_return_typability l agree s x)

let call_return_qualifier_typable_abstract (p k r:q_r) (a b c:q) : Lemma
  (context_ok k a p /\ context_ok r b k /\ qsub (vpa_mutability_qq_abstract_state a b) c ==> context_ok r c p) = ()
let wf_r_typable_call_return_abstract (#t:class_table) (#h:heap) (#i #j:nat) (#p:q_r) (#k:q_r{r_muttype h i == Some k})
  (#a #b #c:qualified_type) (receiver:wf_r_typable t h i a p) (result:wf_r_typable t h j b k)
  (s:qualified_subtype t (vpa_mutability_tt_abstract_state a b) c) : Tot (wf_r_typable t h j c p) =
  let _ = receiver.actual in
  qualified_type_subtype_q_subtype s;
  call_return_qualifier_typable_abstract p k result.actual.rqtype a.sqtype b.sqtype c.sqtype;
  {actual=result.actual; base=BaseTrans result.base (qualified_type_subtype_base_subtype s)}
let refinement_preserves_call_result_abstract (#t:class_table) (#h:heap) (wt:wf_class_table t) (wh:wf_heap t h)
  (#i #j:nat) (#e:nat{r_basetype h i == Some e}) (#p:q_r) (#k:q_r{r_muttype h i == Some k})
  (#x #z:qualified_type) (#a #b:method_sig) (recv:wf_r_typable t h i x p)
  (w:refines t a b) (path:base_subtype t e a.mreceiver.sctype) (result:wf_r_typable t h j a.mret k)
  (s:qualified_subtype t (vpa_mutability_tt_abstract_state x b.mret) z) : Tot (wf_r_typable t h j z p) =
  let v = refinement_preserves_return_typability w (fun d sub q -> heap_agrees wt wh i k sub q) path result in
  wf_r_typable_call_return_abstract recv v s

let call_return_qualifier_typable_readonly (p k r:q_r) (a b c:q) : Lemma
  (context_ok k a p /\ context_ok r b k /\ qsub (vpa_mutability_qq_readonly_state a b) c ==> context_ok r c p) = ()
let wf_r_typable_call_return_readonly (#t:class_table) (#h:heap) (#i #j:nat) (#p:q_r) (#k:q_r{r_muttype h i == Some k})
  (#a #b #c:qualified_type) (receiver:wf_r_typable t h i a p) (result:wf_r_typable t h j b k)
  (s:qualified_subtype t (vpa_mutability_tt_readonly_state a b) c) : Tot (wf_r_typable t h j c p) =
  let _ = receiver.actual in
  qualified_type_subtype_q_subtype s;
  call_return_qualifier_typable_readonly p k result.actual.rqtype a.sqtype b.sqtype c.sqtype;
  {actual=result.actual; base=BaseTrans result.base (qualified_type_subtype_base_subtype s)}
let refinement_preserves_call_result_readonly (#t:class_table) (#h:heap) (wt:wf_class_table t) (wh:wf_heap t h)
  (#i #j:nat) (#e:nat{r_basetype h i == Some e}) (#p:q_r) (#k:q_r{r_muttype h i == Some k})
  (#x #z:qualified_type) (#a #b:method_sig) (recv:wf_r_typable t h i x p)
  (w:refines t a b) (path:base_subtype t e a.mreceiver.sctype) (result:wf_r_typable t h j a.mret k)
  (s:qualified_subtype t (vpa_mutability_tt_readonly_state x b.mret) z) : Tot (wf_r_typable t h j z p) =
  let v = refinement_preserves_return_typability w (fun d sub q -> heap_agrees wt wh i k sub q) path result in
  wf_r_typable_call_return_readonly recv v s

let rec override_args (#t:class_table) (#h:heap) (#k:q_r) (b:q_c{agrees k b})
  (#ps #cs:s_env) (#vs:list value) (old:pairs (typed_value t h k) vs ps)
  (sub:pairs (fun a d -> qualified_subtype t (adapt b a) d) ps cs)
  : Tot (pairs (typed_value t h k) vs cs) (decreases old) =
  match old with
  | PNil -> let PNil = sub in PNil
  | PCons #_ #_ #_ #v #p #_ #_ x xs ->
    let PCons #_ #_ #_ #_ #c #_ #_ s ss = sub in
    let y : typed_value t h k v c = match x with
      | NullVal _ -> NullVal c
      | RefVal j _ u -> RefVal j c (wf_r_typable_override_parameter b #p #c u s) in
    PCons y (override_args b xs ss)

let override_preserves_callee_frame (#t:class_table) (#h:heap) (#i:nat) (#vs:list value)
  (#e:nat{r_basetype h i == Some e}) (#a:method_sig{wf_senv t (initial_env a)}) (#p:method_sig)
  (#b:q_c{class_bound t a.mreceiver.sctype == Some b})
  (w:config t (initial_env p) (frame i vs) h) (s:base_subtype t e a.mreceiver.sctype)
  (_:base_subtype t a.mreceiver.sctype p.mreceiver.sctype) (cmp:compatible t b a p)
  : Tot (config t (initial_env a) (frame i vs) h) =
  let _ = w.env_ok in
  pairs_len cmp.parameters;
  {table=w.table; objects=w.objects; env_ok=();
   correspondence=(fun l k ->
     heap_agrees w.table w.objects i k s b;
     let PCons x xs = w.correspondence l k in
     let RefVal _ _ u = x in
     let _ = cmp.signature_ok in
     override_parameter_qualifier_typable u.actual.rqtype k b p.mreceiver.sqtype a.mreceiver.sqtype;
     let self : wf_r_typable t h i a.mreceiver k = {actual=u.actual; base=s} in
     PCons (RefVal i a.mreceiver self) (override_args b xs cmp.parameters))}

let rec refinement_preserves_callee_frame (#t:class_table) (#h:heap) (#i:nat) (#vs:list value)
  (#e:nat{r_basetype h i == Some e}) (#a #p:method_sig) (rel:refines t a p)
  (w:config t (initial_env p) (frame i vs) h) (s:base_subtype t e a.mreceiver.sctype)
  : Tot (config t (initial_env a) (frame i vs) h) (decreases rel) =
  match rel with
  | Same _ -> w
  | Step _ _ _ path cmp -> override_preserves_callee_frame w s path cmp
  | Chain left right ->
    base_subtype_domain s;
    let path = BaseTrans s (method_signature_refinement_receiver_base left ()) in
    refinement_preserves_callee_frame left (refinement_preserves_callee_frame right w path) s
