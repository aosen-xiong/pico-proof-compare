module Pico.Lookup
open Pico.Syntax
open Pico.Helpers
open Pico.Subtyping
open Pico.ViewpointAdaptation
open FStar.List.Tot

let class_bound (t:class_table) (c:nat) =
  match gget t c with None -> None | Some d -> Some d.signature.class_qualifier

noeq type collect_fields (t:class_table) : nat -> list field_def -> Type0 =
  | Missing : c:nat{gget t c == None} -> collect_fields t c []
  | Root : c:nat -> d:class_def{gget t c == Some d /\ d.signature.super == None} ->
      collect_fields t c []
  | Inherit : c:nat -> d:class_def{gget t c == Some d} ->
      p:nat{d.signature.super == Some p} -> xs:list field_def ->
      collect_fields t p xs -> collect_fields t c (xs @ d.body.fields)

noeq type field_lookup (t:class_table) (c i:nat) (f:field_def) =
  | Lookup : xs:list field_def{gget xs i == Some f} -> collect_fields t c xs -> field_lookup t c i f
noeq type sf_assignability_rel (t:class_table) (c i:nat) (k:assignability) =
  | Slot : f:field_def{f.ftype.fassign == k} -> field_lookup t c i f -> sf_assignability_rel t c i k
noeq type sf_mutability_rel (t:class_table) (c i:nat) (k:q_f) =
  | Mutability : f:field_def{f.ftype.mutability == k} -> field_lookup t c i f -> sf_mutability_rel t c i k

let rec collect_fields_deterministic_rel (#t:class_table) (#c:nat) (#xs #ys:list field_def)
  (u:collect_fields t c xs) (v:collect_fields t c ys)
  : Lemma (xs == ys) (decreases u) =
  match u with
  | Inherit _ _ _ _ a -> (match v with Inherit _ _ _ _ b -> collect_fields_deterministic_rel a b)
  | Missing _ -> (match v with Missing _ -> ())
  | Root _ _ -> (match v with Root _ _ -> ())

let field_lookup_deterministic_rel (#t:class_table) (#c #i:nat) (#f #g:field_def)
  (u:field_lookup t c i f) (v:field_lookup t c i g) : Lemma (f == g) =
  let Lookup _ a = u in let Lookup _ b = v in collect_fields_deterministic_rel a b

let rec prefix_get (#a:Type0) (xs ys:list a) (i:nat)
  : Lemma (requires i < length xs) (ensures gget (xs @ ys) i == gget xs i) (decreases xs) =
  match xs with _::zs -> if i > 0 then prefix_get zs ys (i-1)

let field_inheritance_preserves_type (#t:class_table) (c:nat) (#p #i:nat) (#f:field_def)
  (d:class_def{gget t c == Some d /\ d.signature.super == Some p})
  (l:field_lookup t p i f) : Tot (field_lookup t c i f) =
  let Lookup xs a = l in
  prefix_get xs d.body.fields i;
  Lookup (xs @ d.body.fields) (Inherit c d p xs a)

let rec field_inheritance_subtyping (#t:class_table) (#c #d #i:nat) (#f:field_def)
  (s:base_subtype t c d) (l:field_lookup t d i f) : Tot (field_lookup t c i f) (decreases s) =
  match s with
  | BaseRefl _ -> l
  | BaseTrans a b -> field_inheritance_subtyping a (field_inheritance_subtyping b l)
  | BaseExtends x _ ->
    let Some u = gget t x in field_inheritance_preserves_type x u l

let sf_def_subtyping (#t:class_table) (#c #d #i:nat) (#f:field_def)
  (s:base_subtype t c d) (l:field_lookup t d i f) : Tot (field_lookup t c i f) =
  field_inheritance_subtyping s l
let sf_assignability_subtyping (#t:class_table) (#c #d #i:nat) (#k:assignability)
  (s:base_subtype t c d) (a:sf_assignability_rel t d i k) : Tot (sf_assignability_rel t c i k) =
  let Slot f l = a in Slot f (sf_def_subtyping s l)
let sf_assignability_deterministic_rel (#t:class_table) (#c #i:nat) (#a #b:assignability)
  (u:sf_assignability_rel t c i a) (v:sf_assignability_rel t c i b) : Lemma (a == b) =
  let Slot _ x = u in let Slot _ y = v in field_lookup_deterministic_rel x y

let constructor_def_lookup (t:class_table) (c:nat) =
  match gget t c with None -> None | Some d -> Some d.body.constructor
let constructor_sig_lookup (t:class_table) (c:nat) =
  match constructor_def_lookup t c with None -> None | Some d -> Some d.csignature
let constructor_def_lookup_dom (t:class_table) (c:nat) (k:constructor_def) : Lemma
  (constructor_def_lookup t c == Some k ==> c < length t) = ()
let constructor_sig_lookup_dom (t:class_table) (c:nat) (k:constructor_sig) : Lemma
  (constructor_sig_lookup t c == Some k ==> c < length t) = ()
let constructor_sig_lookup_implies_def (t:class_table) (c:nat) (k:constructor_sig) : Lemma
  (constructor_sig_lookup t c == Some k ==>
   (exists d. constructor_def_lookup t c == Some d /\ d.csignature == k)) =
  match constructor_def_lookup t c with None -> () | Some _ -> ()

let wf_stypeuse (t:class_table) (x:q) (c:nat) : prop =
  exists b. class_bound t c == Some b /\ qsub (vpa_mutability_bound x b) x /\ c < length t
let wf_field (t:class_table) (f:field_def) : prop =
  wf_stypeuse t (field_q f.ftype.mutability) f.ftype.f_base_type
let wf_type (t:class_table) (a:qualified_type) : prop = wf_stypeuse t a.sqtype a.sctype
let wf_senv (t:class_table) (g:s_env) : prop = 0 < length g /\ all (wf_type t) g
let senv_var_domain (t:class_table) (g:s_env) (i:nat) (a:qualified_type)
  : Lemma (requires wf_senv t g /\ gget g i == Some a) (ensures a.sctype < length t) =
  forall_nth_error (wf_type t) g i a

let rec gget_method (xs:list method_def) (m:nat) : Tot (option method_def) =
  match xs with
  | [] -> None
  | x::ys -> if x.msignature.mname = m then Some x else gget_method ys m
let merge_methods (xs ys:list method_def) =
  ys @ filter (fun d -> None? (gget_method ys d.msignature.mname)) xs

noeq type collect_methods (t:class_table) : nat -> list method_def -> Type0 =
  | MAbsent : c:nat{gget t c == None} -> collect_methods t c []
  | MRoot : c:nat{c < length t} -> d:class_def{gget t c == Some d /\ d.signature.super == None} ->
      collect_methods t c d.body.methods
  | MInherit : c:nat{c < length t} -> d:class_def{gget t c == Some d} ->
      p:nat{d.signature.super == Some p /\ p < length t /\ p < d.signature.cname} ->
      xs:list method_def -> collect_methods t p xs -> collect_methods t c (merge_methods xs d.body.methods)

noeq type find_method (t:class_table) (n:nat) : nat -> method_def -> Type0 =
  | Here : c:nat -> d:class_def{gget t c == Some d} ->
      a:method_def{gget_method d.body.methods n == Some a} -> find_method t n c a
  | Above : c:nat -> d:class_def{gget t c == Some d /\ gget_method d.body.methods n == None} ->
      p:nat{d.signature.super == Some p} -> a:method_def -> find_method t n p a -> find_method t n c a

let rec gget_method_name_consistent (xs:list method_def) (n:nat) (a:method_def)
  : Lemma (requires gget_method xs n == Some a) (ensures a.msignature.mname == n) (decreases xs) =
  match xs with x::ys -> if x.msignature.mname <> n then gget_method_name_consistent ys n a
let rec find_method_with_name_consistent (#t:class_table) (#n #c:nat) (#a:method_def)
  (u:find_method t n c a) : Lemma (a.msignature.mname == n) (decreases u) =
  match u with
  | Here _ d x -> gget_method_name_consistent d.body.methods n x
  | Above _ _ _ _ r -> find_method_with_name_consistent r
let rec find_method_with_name_deterministic (#t:class_table) (#n #c:nat) (#a #b:method_def)
  (u:find_method t n c a) (v:find_method t n c b) : Lemma (a == b) (decreases u) =
  match u with
  | Here _ _ _ -> (match v with Here _ _ _ -> ())
  | Above _ _ _ _ l -> (match v with Above _ _ _ _ r -> find_method_with_name_deterministic l r)
