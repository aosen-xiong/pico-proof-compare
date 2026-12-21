theory PicoSyntax imports ViewpointAdaptation begin

type_synonym s_env = "qualified_type list"
datatype expr = ENull | EVar nat | EField nat nat
datatype stmt = SSkip | SLocal qualified_type nat | SVarAss nat expr
  | SFldWrite nat nat nat | SNew nat bound_q nat "nat list"
  | SCall nat nat nat "nat list" | SSeq stmt stmt

datatype field_type = FieldType (fassign: assignability) (mutability: field_q) (f_base_type: nat)
datatype field_def = FieldDef (ftype: field_type) (fname: nat)
type_synonym constructor_body = "(nat \<times> nat) list"
datatype constructor_sig = CtorSig (cqualifier: bound_q) (cparams: "qualified_type list")
type_synonym constructor_def = constructor_sig
datatype method_body = MethodBody (mbody_stmt: stmt) (mreturn: nat)
datatype method_scope = AbstractState | ConcreteState | ReadonlyState | TransitiveState

definition readonly_scope where
  "readonly_scope s \<longleftrightarrow> s = ReadonlyState \<or> s = TransitiveState"
definition strict_scope where
  "strict_scope s \<longleftrightarrow> s = ConcreteState \<or> s = TransitiveState"

datatype method_sig = MethodSig (mscope: method_scope) (mret: qualified_type)
  (mname: nat) (mreceiver: qualified_type) (mparams: "qualified_type list")
datatype method_def = MethodDef (msignature: method_sig) (mbody: method_body)
datatype class_body = ClassBody (cfields: "field_def list") (ctor: constructor_def)
  (cmethods: "method_def list")
datatype class_sig = ClassSig (class_qualifier: bound_q) (cname: nat) (parent_class: "nat option")
datatype class_def = ClassDef (csig: class_sig) (cbody: class_body)
type_synonym class_table = "class_def list"
datatype program_def = Program (classes_of: class_table) (main_statement: stmt)
type_synonym runtime_type = "runtime_q \<times> nat"
datatype pvalue = Null_a | Iot nat
type_synonym r_env = "pvalue list"
datatype obj = Obj (rt_type: runtime_type) (fields_map: "pvalue list")
type_synonym pheap = "obj list"

end
