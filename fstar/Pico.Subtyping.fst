module Pico.Subtyping
open Pico.Syntax
open Pico.Helpers
open FStar.List.Tot

let scope_sub (x y:method_scope) = x = y || y = AbstractState || x = TransitiveState
let qsub (x y:q) = (x = y && x <> Lost) || y = RO || x = Bot
let parent_lookup (t:class_table) (i:nat) =
  match gget t i with None -> None | Some d -> d.signature.super

noeq type base_subtype (t:class_table) : nat -> nat -> Type0 =
  | BaseRefl : c:nat{c < length t} -> base_subtype t c c
  | BaseTrans : #c:nat -> #d:nat -> #e:nat ->
      base_subtype t c d -> base_subtype t d e -> base_subtype t c e
  | BaseExtends : c:nat{c < length t} ->
      d:nat{d < length t /\ parent_lookup t c == Some d} -> base_subtype t c d

noeq type qualified_subtype (t:class_table) : qualified_type -> qualified_type -> Type0 =
  | QSub : a:qualified_type{a.sctype < length t} ->
      b:qualified_type{b.sctype < length t /\ qsub a.sqtype b.sqtype} ->
      base_subtype t a.sctype b.sctype -> qualified_subtype t a b
  | QTrans : #a:qualified_type -> #b:qualified_type -> #c:qualified_type ->
      qualified_subtype t a b -> qualified_subtype t b c -> qualified_subtype t a c
  | QRefl : a:qualified_type{a.sctype < length t /\ a.sqtype <> Lost} -> qualified_subtype t a a

let concrete_assignability_submethod (callee caller:method_scope) : Lemma
  (strict_scope caller /\ scope_sub callee caller ==> strict_scope callee) = ()
let readonly_state_submethod (callee caller:method_scope) : Lemma
  (readonly_scope caller /\ scope_sub callee caller ==> readonly_scope callee) = ()
let lost_subtype_refl () : Lemma (not (qsub Lost Lost)) = ()
let q_subtype_trans (a b c:q) : Lemma (qsub a b /\ qsub b c ==> qsub a c) = ()

let rec base_subtype_domain (#t:class_table) (#c #d:nat) (w:base_subtype t c d)
  : Lemma (c < length t /\ d < length t) (decreases w) =
  match w with
  | BaseRefl _ | BaseExtends _ _ -> ()
  | BaseTrans l r -> base_subtype_domain l; base_subtype_domain r

let rec qualified_type_subtype_base_subtype (#t:class_table) (#a #b:qualified_type)
  (w:qualified_subtype t a b) : Tot (base_subtype t a.sctype b.sctype) (decreases w) =
  match w with
  | QSub _ _ e -> e
  | QRefl x -> BaseRefl x.sctype
  | QTrans l r -> BaseTrans (qualified_type_subtype_base_subtype l) (qualified_type_subtype_base_subtype r)

let rec qualified_type_subtype_q_subtype (#t:class_table) (#a #b:qualified_type)
  (w:qualified_subtype t a b) : Lemma (qsub a.sqtype b.sqtype) (decreases w) =
  match w with
  | QSub _ _ _ | QRefl _ -> ()
  | QTrans #_ #_ #y #_ l r ->
    qualified_type_subtype_q_subtype l;
    qualified_type_subtype_q_subtype r;
    q_subtype_trans a.sqtype y.sqtype b.sqtype
