module Pico.Dispatch
open Pico.Syntax
open Pico.Helpers
open Pico.Subtyping
open Pico.Lookup
open Pico.Typing
open FStar.List.Tot

let method_lookup_wf_class (#t:class_table) (w:wf_class_table t) (c:nat{c < length t})
  (d:class_def{gget t c == Some d}) (a:method_def{mem a d.body.methods}) : Tot (wf_method t c a) =
  find_class_cname_consistent w c d;
  match w.at_class c d with OtherClass _ _ methods _ _ -> methods a

let rec method_member (xs:list method_def) (n:nat) (a:method_def)
  : Lemma (requires gget_method xs n == Some a) (ensures mem a xs) (decreases xs) =
  match xs with x::ys -> if x.msignature.mname <> n then method_member ys n a

noeq type selected (t:class_table) (c:nat) (a:method_def) = {
  owner:nat;
  decl:d:class_def{gget t owner == Some d /\ mem a d.body.methods};
  path:base_subtype t c owner;
  well_formed:wf_method t owner a
}

let rec method_lookup_in_wellformed_inherited (#t:class_table) (w:wf_class_table t)
  (#c:nat{c < length t}) (#n:nat) (#a:method_def) (u:find_method t n c a)
  : Tot (selected t c a) (decreases u) =
  match u with
  | Here _ d _ ->
    method_member d.body.methods n a;
    {owner=c; decl=d; path=BaseRefl c; well_formed=method_lookup_wf_class w c d a}
  | Above _ d p _ l ->
    parent_implies_strict_ordering w c d p;
    let r = method_lookup_in_wellformed_inherited w l in
    {owner=r.owner; decl=r.decl; path=BaseTrans (BaseExtends c p) r.path; well_formed=r.well_formed}

let rec method_inheritance_exists (#t:class_table) (w:wf_class_table t)
  (#c #p #n:nat) (#a:method_def) (s:base_subtype t c p) (l:find_method t n p a)
  : Tot (b:method_def & find_method t n c b) (decreases s) =
  match s with
  | BaseRefl _ -> (| a, l |)
  | BaseTrans left right ->
    let (| _, mid |) = method_inheritance_exists w right l in
    method_inheritance_exists w left mid
  | BaseExtends _ _ ->
    let Some d = gget t c in
    match gget_method d.body.methods n with
    | None -> (| a, Above c d p a l |)
    | Some b -> (| b, Here c d b |)

let rec method_signature_refines_subtype (#t:class_table) (w:wf_class_table t)
  (#c #p #n:nat) (#a #b:method_def) (s:base_subtype t c p)
  (x:find_method t n c a) (y:find_method t n p b)
  : Tot (refines t a.msignature b.msignature) (decreases s) =
  match s with
  | BaseRefl _ -> find_method_with_name_deterministic x y; Same a.msignature
  | BaseTrans left right ->
    let (| _, mid |) = method_inheritance_exists w right y in
    Chain (method_signature_refines_subtype w left x mid) (method_signature_refines_subtype w right mid y)
  | BaseExtends _ _ ->
    let Some d = gget t c in
    match gget_method d.body.methods n with
    | None ->
      find_method_with_name_deterministic x (Above c d p b y);
      Same a.msignature
    | Some m ->
      find_method_with_name_deterministic x (Here c d m);
      method_member d.body.methods n m;
      let wa = method_lookup_wf_class w c d a in
      let parent = method_lookup_in_wellformed_inherited w y in
      wf_method_receiver_class wa;
      wf_method_receiver_class parent.well_formed;
      stmt_typing_wf_env wa.typed;
      find_method_with_name_consistent x;
      let bound = d.signature.class_qualifier in
      Step a.msignature b.msignature bound (BaseTrans s parent.path) (wa.overrides d p b bound y)
