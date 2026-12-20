import Std

namespace Pico

abbrev Var := Nat

abbrev method_name := Nat

abbrev class_name := Nat

inductive q where
  | Mut
  | Imm
  | RDM
  | RO
  | Lost
  | Bot
  deriving DecidableEq
open q

inductive q_f where
  | Mut_f
  | Imm_f
  | RDM_f
  | RO_f
  deriving DecidableEq
open q_f

inductive q_c where
  | Mut_c
  | Imm_c
  | RDM_c
  deriving DecidableEq
open q_c

inductive a where
  | Assignable
  | Final
  | RDA
  deriving DecidableEq
open a

structure qualified_type where
  sqtype : q
  sctype : class_name
  deriving DecidableEq

abbrev s_env := List qualified_type

inductive expr where
  | ENull : expr
  | EVar : Var → expr
  | EField : Var → Var → expr
  deriving DecidableEq
open expr

inductive stmt where
  | SSkip : stmt
  | SLocal : qualified_type → Var → stmt
  | SVarAss : Var → expr → stmt
  | SFldWrite : Var → Var → Var → stmt
  | SNew : Var → q_c → class_name → List Var → stmt
  | SCall : Var → Var → method_name → List Var → stmt
  | SSeq : stmt → stmt → stmt
  deriving DecidableEq
open stmt

structure field_type where
  assignability : a
  mutability : q_f
  f_base_type : class_name

structure field_def where
  ftype : field_type
  fname : Var

structure constructor_body where
  assignments : List (Var × Var)

structure constructor_sig where
  cqualifier : q_c
  cparams : List qualified_type

structure constructor_def where
  csignature : constructor_sig

structure method_body where
  mbody_stmt : stmt
  mreturn : Var

inductive method_scope where
  | AbstractState
  | ConcreteState
  | ReadonlyState
  | TransitiveState
  deriving DecidableEq
open method_scope

def readonly_state_method_scope (mt : method_scope) : Prop :=
  mt = ReadonlyState ∨ mt = TransitiveState

def strict_assignability_method_scope (mt : method_scope) : Prop :=
  mt = ConcreteState ∨ mt = TransitiveState

structure method_sig where
  mscope : method_scope
  mret : qualified_type
  mname : method_name
  mreceiver : qualified_type
  mparams : List qualified_type

structure method_def where
  msignature : method_sig
  mbody : method_body

structure class_body where
  fields : List field_def
  constructor : constructor_def
  methods : List method_def

structure class_sig where
  class_qualifier : q_c
  cname : class_name
  super : Option class_name

structure class_def where
  signature : class_sig
  body : class_body

structure program_def where
  classes : List class_def
  main_statement : stmt

abbrev class_table := List class_def

inductive q_r where
  | Mut_r
  | Imm_r
  deriving DecidableEq
open q_r

structure runtime_type where
  rqtype : q_r
  rctype : class_name

abbrev Loc := Nat

inductive value where
  | Null_a : value
  | Iot : Loc → value
  deriving DecidableEq
open value

abbrev var_mapping := List value

structure r_env where
  vars : var_mapping

def set_vars (_ : r_env) (xs : var_mapping) : r_env := ⟨xs⟩

abbrev fields_mapping := List value

structure Obj where
  rt_type : runtime_type
  fields_map : fields_mapping

def set_fields_map (o : Obj) (xs : fields_mapping) : Obj := ⟨o.rt_type, xs⟩

abbrev heap := List Obj

end Pico
