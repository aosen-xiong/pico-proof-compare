module Pico.Typing
open Pico.Syntax
open Pico.Helpers
open Pico.Subtyping
open Pico.ViewpointAdaptation
open Pico.Lookup
open FStar.List.Tot

let field_view (s:method_scope) (x:q) (f:field_def) =
  let view = if readonly_scope s then vpa_mutability_stype_fld_readonly_state
             else vpa_mutability_stype_fld_abstract_state in
  {sqtype=view x f.ftype.mutability; sctype=f.ftype.f_base_type}
let call_view (s:method_scope) =
  if readonly_scope s then vpa_mutability_tt_readonly_state else vpa_mutability_tt_abstract_state
let slot_view (s:method_scope) = if strict_scope s then vpa_assignability_cs_ts else vpa_assignability
let adapt (b:q_c) (a:qualified_type) =
  {a with sqtype=vpa_mutability_qq_abstract_state (bound_q b) a.sqtype}
let initial_env (m:method_sig) = m.mreceiver::m.mparams
let nonmutable (a:qualified_type) : prop =
  a.sqtype == RO \/ a.sqtype == Lost \/ a.sqtype == RDM \/ a.sqtype == Imm
let no_mutable_roots (m:method_sig) = all nonmutable (initial_env m)

noeq type pairs (#a #b:Type0) (r:a -> b -> Type0) : list a -> list b -> Type0 =
  | PNil : pairs r [] []
  | PCons : #x:a -> #y:b -> #xs:list a -> #ys:list b ->
      r x y -> pairs r xs ys -> pairs r (x::xs) (y::ys)

noeq type compatible (t:class_table) (b:q_c) (u v:method_sig) = {
  signature_ok:u0:unit{u.mname == v.mname /\ u.mscope == v.mscope /\
                   qsub (adapt b v.mreceiver).sqtype u.mreceiver.sqtype};
  ret_sub:qualified_subtype t u.mret (adapt b v.mret);
  parameters:pairs (fun a d -> qualified_subtype t (adapt b a) d) v.mparams u.mparams
}

noeq type refines (t:class_table) : method_sig -> method_sig -> Type0 =
  | Same : a:method_sig -> refines t a a
  | Step : a:method_sig{wf_senv t (initial_env a)} -> u:method_sig ->
      b:q_c{class_bound t a.mreceiver.sctype == Some b} ->
      base_subtype t a.mreceiver.sctype u.mreceiver.sctype -> compatible t b a u -> refines t a u
  | Chain : #a:method_sig -> #b:method_sig -> #c:method_sig ->
      refines t a b -> refines t b c -> refines t a c

noeq type expr_has_type (t:class_table) (g:s_env) (s:method_scope) : expr -> qualified_type -> Type0 =
  | TNull : a:qualified_type{wf_senv t g /\ a.sctype < length t} -> expr_has_type t g s ENull a
  | TVar : x:var -> a:qualified_type{wf_senv t g /\ gget g x == Some a} ->
      expr_has_type t g s (EVar x) a
  | TField : x:var -> a:qualified_type{wf_senv t g /\ gget g x == Some a} ->
      n:nat -> f:field_def -> field_lookup t a.sctype n f -> expr_has_type t g s (EField x n) (field_view s a.sqtype f)

noeq type receiver_ok (t:class_table) (s:method_scope) (a b:qualified_type) =
  | Ordinary : qualified_subtype t a (call_view s a b) -> receiver_ok t s a b
  | Special : ok:unit{a.sqtype == RO /\ b.sqtype == RDM} -> base_subtype t a.sctype b.sctype -> receiver_ok t s a b

noeq type stmt_typing (t:class_table) (s:method_scope) : s_env -> stmt -> s_env -> Type0 =
  | TSkip : g:s_env{wf_senv t g} -> stmt_typing t s g SSkip g
  | TLocal : g:s_env{wf_senv t g} -> a:qualified_type{wf_type t a} ->
      x:var{gget g x == None /\ gget (g @ [a]) x == Some a} ->
      stmt_typing t s g (SLocal a x) (g @ [a])
  | TAssign : g:s_env{wf_senv t g} -> e:expr -> a:qualified_type -> expr_has_type t g s e a ->
      r:qualified_type{gget g 0 == Some r} -> x:var{x <> 0} -> b:qualified_type{gget g x == Some b} ->
      qualified_subtype t a b -> stmt_typing t s g (SVarAss x e) g
  | TWrite : g:s_env{wf_senv t g} -> x:var -> a:qualified_type{gget g x == Some a} ->
      y:var -> b:qualified_type{gget g y == Some b} -> r:qualified_type{gget g 0 == Some r} ->
      n:nat -> f:field_def -> field_lookup t a.sctype n f ->
      k:assignability{slot_view s a.sqtype k == Assignable} -> sf_assignability_rel t a.sctype n k ->
      qualified_subtype t b (field_view s a.sqtype f) -> stmt_typing t s g (SFldWrite x n y) g
  | TNew : g:s_env{wf_senv t g} -> x:var{x <> 0} -> a:qualified_type{gget g x == Some a} ->
      xs:list var -> ts:s_env{lookup_list g xs == Some ts} -> r:qualified_type{gget g 0 == Some r} ->
      b:q_c -> c:nat -> k:constructor_sig{constructor_sig_lookup t c == Some k /\
        vpa_mutability_bound (bound_q b) k.cqualifier == bound_q b} ->
      pairs (qualified_subtype t) ts (map (adapt b) k.cparams) ->
      qualified_subtype t {sqtype=bound_q b; sctype=c} a -> stmt_typing t s g (SNew x b c xs) g
  | TCall : g:s_env{wf_senv t g} -> x:var{x <> 0} -> a:qualified_type{gget g x == Some a} ->
      y:var -> b:qualified_type{gget g y == Some b} -> xs:list var -> ts:s_env{lookup_list g xs == Some ts} ->
      r:qualified_type{gget g 0 == Some r} -> n:nat -> d:method_def{scope_sub d.msignature.mscope s} ->
      find_method t n b.sctype d -> qualified_subtype t (call_view s b d.msignature.mret) a ->
      receiver_ok t s b d.msignature.mreceiver ->
      pairs (fun v p -> qualified_subtype t v (call_view s b p)) ts d.msignature.mparams ->
      stmt_typing t s g (SCall x n y xs) g
  | TSeq : g:s_env{wf_senv t g} -> h:s_env -> k:s_env -> a:stmt -> b:stmt ->
      stmt_typing t s g a h -> stmt_typing t s h b k -> stmt_typing t s g (SSeq a b) k

let stmt_typing_wf_env (#t:class_table) (#s:method_scope) (#g #z:s_env) (#a:stmt)
  (w:stmt_typing t s g a z) : Lemma (wf_senv t g) =
  match w with
  | TSkip _ | TLocal _ _ _ | TAssign _ _ _ _ _ _ _ _
  | TWrite _ _ _ _ _ _ _ _ _ _ _ _ | TNew _ _ _ _ _ _ _ _ _ _ _
  | TCall _ _ _ _ _ _ _ _ _ _ _ _ _ _ | TSeq _ _ _ _ _ _ _ -> ()

let init_type (b:q_c) (f:field_def) =
  {sqtype=vpa_mutability_constructor_fld b f.ftype.mutability; sctype=f.ftype.f_base_type}

noeq type wf_constructor (t:class_table) (c:nat) (k:constructor_sig) = {
  ctor_ok:u0:unit{class_bound t c == Some k.cqualifier /\ all (wf_type t) k.cparams};
  slots:fs:list field_def{length k.cparams == length fs};
  layout:collect_fields t c slots;
  params_ok:pairs (fun a f -> qualified_subtype t (adapt k.cqualifier a) (init_type k.cqualifier f)) k.cparams slots
}

noeq type wf_method (t:class_table) (c:nat) (d:method_def) = {
  method_ok:u0:unit{wf_type t d.msignature.mret /\ d.msignature.mreceiver.sctype == c /\
    (readonly_scope d.msignature.mscope ==> no_mutable_roots d.msignature)};
  output:s_env;
  typed:stmt_typing t d.msignature.mscope (initial_env d.msignature) d.mbody.mbody_stmt output;
  result_type:a:qualified_type{d.mbody.mreturn < length output /\ gget output d.mbody.mreturn == Some a};
  result_sub:qualified_subtype t result_type d.msignature.mret;
  overrides:(u:class_def{gget t c == Some u} -> p:nat{u.signature.super == Some p} ->
    v:method_def -> b:q_c{class_bound t c == Some b} -> find_method t d.msignature.mname p v ->
    Tot (compatible t b d.msignature v.msignature))
}

let wf_method_receiver_class (#t:class_table) (#c:nat) (#d:method_def) (w:wf_method t c d)
  : Lemma (d.msignature.mreceiver.sctype == c) = let _ = w.method_ok in ()
let wf_method_readonly_roots (#t:class_table) (#c:nat) (#d:method_def) (w:wf_method t c d)
  : Lemma (readonly_scope d.msignature.mscope ==> no_mutable_roots d.msignature) =
  let _ = w.method_ok in ()

let rec unique_methods (ds:list method_def) : Tot prop =
  match ds with
  | [] -> True
  | x::ys -> gget_method ys x.msignature.mname == None /\ unique_methods ys

let parent_fields_ok (t:class_table) (d:class_def) (p:nat) (fs:list field_def) : prop =
  match class_bound t p with
  | None -> fs == []
  | Some b -> (d.signature.class_qualifier == b \/ b == RDM_c) /\ all (wf_field t) fs

noeq type wf_class (t:class_table) (d:class_def) =
  | ObjectClass : ok:unit{d.signature.super == None /\ d.signature.class_qualifier == RDM_c /\
      d.body.fields == [] /\ d.body.methods == [] /\
      parent_lookup t d.signature.cname == None /\
      constructor_def_lookup t d.signature.cname == Some d.body.constructor /\
      class_bound t d.signature.cname == Some d.body.constructor.csignature.cqualifier /\
      d.body.constructor.csignature.cparams == []} ->
      collect_fields t d.signature.cname [] -> wf_class t d
  | OtherClass : p:nat{d.signature.super == Some p /\ p < d.signature.cname /\ unique_methods d.body.methods} ->
      wf_constructor t d.signature.cname d.body.constructor.csignature ->
      (m:method_def{mem m d.body.methods} -> Tot (wf_method t d.signature.cname m)) ->
      fs:list field_def{parent_fields_ok t d p fs} -> collect_fields t d.signature.cname fs -> wf_class t d

noeq type wf_class_table (t:class_table) = {
  root:d:class_def{gget t 0 == Some d /\ d.signature.super == None};
  indices:u0:unit{forall i d. gget t i == Some d ==> d.signature.cname == i /\ (i > 0 ==> d.signature.super =!= None)};
  at_class:(i:nat -> d:class_def{gget t i == Some d} -> Tot (wf_class t d))
}

let find_class_cname_consistent (#t:class_table) (w:wf_class_table t) (i:nat) (d:class_def)
  : Lemma (gget t i == Some d ==> d.signature.cname == i) = let _ = w.indices in ()
let parent_implies_strict_ordering (#t:class_table) (w:wf_class_table t) (c:nat) (d:class_def) (p:nat)
  : Lemma (requires c < length t /\ gget t c == Some d /\ d.signature.super == Some p) (ensures p < c) =
  find_class_cname_consistent w c d;
  match w.at_class c d with OtherClass _ _ _ _ _ -> ()

let collect_fields_exists (#t:class_table) (w:wf_class_table t) (c:nat{c < length t})
  : Tot (fs:list field_def & collect_fields t c fs) =
  let Some d = gget t c in
  find_class_cname_consistent w c d;
  match w.at_class c d with
  | ObjectClass _ f -> (| [], f |)
  | OtherClass _ _ _ fs f -> (| fs, f |)

let find_overriding_method_deterministic (#t:class_table) (#n #c:nat) (#a #b:method_def)
  (_:wf_class_table t) (_:unit{c < length t}) (u:find_method t n c a) (v:find_method t n c b)
  : Lemma (a == b) = find_method_with_name_deterministic u v
