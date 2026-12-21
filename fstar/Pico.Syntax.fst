module Pico.Syntax

type var = nat
type method_name = nat
type class_name = nat
type q = | Mut | Imm | RDM | RO | Lost | Bot
type q_f = | Mut_f | Imm_f | RDM_f | RO_f
type q_c = | Mut_c | Imm_c | RDM_c
type assignability = | Assignable | Final | RDA
type qualified_type = { sqtype:q; sctype:class_name }
type s_env = list qualified_type

type expr =
  | ENull
  | EVar : var -> expr
  | EField : var -> var -> expr

type stmt =
  | SSkip
  | SLocal : qualified_type -> var -> stmt
  | SVarAss : var -> expr -> stmt
  | SFldWrite : var -> var -> var -> stmt
  | SNew : var -> q_c -> class_name -> list var -> stmt
  | SCall : var -> var -> method_name -> list var -> stmt
  | SSeq : stmt -> stmt -> stmt

type field_type = { fassign:assignability; mutability:q_f; f_base_type:class_name }
type field_def = { ftype:field_type; fname:var }
type constructor_body = { assignments:list (var & var) }
type constructor_sig = { cqualifier:q_c; cparams:list qualified_type }
type constructor_def = { csignature:constructor_sig }
type method_body = { mbody_stmt:stmt; mreturn:var }
type method_scope = | AbstractState | ConcreteState | ReadonlyState | TransitiveState
let readonly_scope (s:method_scope) = s = ReadonlyState || s = TransitiveState
let strict_scope (s:method_scope) = s = ConcreteState || s = TransitiveState
type method_sig = { mscope:method_scope; mret:qualified_type; mname:method_name;
                    mreceiver:qualified_type; mparams:list qualified_type }
type method_def = { msignature:method_sig; mbody:method_body }
type class_body = { fields:list field_def; constructor:constructor_def; methods:list method_def }
type class_sig = { class_qualifier:q_c; cname:class_name; super:option class_name }
type class_def = { signature:class_sig; body:class_body }
type class_table = list class_def
type program_def = { classes:class_table; main_statement:stmt }

type q_r = | Mut_r | Imm_r
type runtime_type = { rqtype:q_r; rctype:class_name }
type loc = nat
type value = | Null_a | Iot : loc -> value
type var_mapping = list value
type r_env = { vars:var_mapping }
let set_vars (_:r_env) (vs:var_mapping) = { vars=vs }
type fields_mapping = list value
type obj = { rt_type:runtime_type; fields_map:fields_mapping }
let set_fields_map (o:obj) (vs:fields_mapping) = {o with fields_map=vs}
type heap = list obj
