module Pico.ViewpointAdaptation
open Pico.Syntax

let field_q (f:q_f) = match f with
  | Mut_f -> Mut | Imm_f -> Imm | RDM_f -> RDM | RO_f -> RO
let bound_q (b:q_c) = match b with
  | Mut_c -> Mut | Imm_c -> Imm | RDM_c -> RDM
let runtime_q (r:q_r) = match r with Mut_r -> Mut | Imm_r -> Imm

let vpa_mutability_qq_abstract_state (x y:q) =
  if y = RDM then (if x = RO then Lost else x) else y
let vpa_mutability_qq_readonly_state (x y:q) =
  if y = Mut && x <> Mut then Lost else vpa_mutability_qq_abstract_state x y
let vpa_mutability_tt_abstract_state (x y:qualified_type) =
  {y with sqtype=vpa_mutability_qq_abstract_state x.sqtype y.sqtype}
let vpa_mutability_tt_readonly_state (x y:qualified_type) =
  {y with sqtype=vpa_mutability_qq_readonly_state x.sqtype y.sqtype}
let vpa_mutability_stype_fld_abstract_state (x:q) (f:q_f) =
  vpa_mutability_qq_abstract_state x (field_q f)
let vpa_mutability_stype_fld_readonly_state (x:q) (f:q_f) =
  vpa_mutability_qq_readonly_state x (field_q f)
let vpa_assignability (x:q) (a:assignability) =
  if a = Assignable || (x = Mut && a = RDA) then Assignable else Final
let vpa_assignability_cs_ts (x:q) (a:assignability) =
  if x = Mut then vpa_assignability x a else Final
let vpa_mutability_bound (x:q) (b:q_c) = vpa_mutability_qq_abstract_state x (bound_q b)
let vpa_mutability_constructor_fld (b:q_c) (f:q_f) =
  vpa_mutability_stype_fld_abstract_state (bound_q b) f
let vpa_mutability_runtime (r:q_r) (y:q) = vpa_mutability_qq_abstract_state (runtime_q r) y
let vpa_mutability_rec_fld (r:q_r) (f:q_f) = vpa_mutability_runtime r (field_q f)
let vpa_mutability_object_creation (r:q_r) (b:q_c) = match b with
  | Mut_c -> Mut_r | Imm_c -> Imm_r | RDM_c -> r

let vpa_mutability_readonly_state_mut_mut () : Lemma
  (vpa_mutability_qq_readonly_state Mut Mut == Mut) = ()
let vpa_mutability_type_readonly_state_mut_mut (c:class_name) : Lemma
  (let t = {sqtype=Mut; sctype=c} in vpa_mutability_tt_readonly_state t t == t) = ()
let vpa_mutability_field_readonly_state_mut_mut () : Lemma
  (vpa_mutability_stype_fld_readonly_state Mut Mut_f == Mut) = ()
let vpa_mutability_field_readonly_state_ro_mut_is_lost () : Lemma
  (vpa_mutability_stype_fld_readonly_state RO Mut_f == Lost) = ()
let vpa_mutability_field_readonly_state_ro_rdm_is_lost () : Lemma
  (vpa_mutability_stype_fld_readonly_state RO RDM_f == Lost) = ()
let vpa_mutability_field_readonly_state_rdm_rdm () : Lemma
  (vpa_mutability_stype_fld_readonly_state RDM RDM_f == RDM) = ()
let concrete_assignable_implies_assignable (x:q) (a:assignability) : Lemma
  (vpa_assignability_cs_ts x a == Assignable ==> vpa_assignability x a == Assignable) = ()
