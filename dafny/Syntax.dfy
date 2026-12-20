module Syntax {
  import opened Pico

  datatype Opt<T> = None | Some(item: T)
  type Var = nat
  type ClassName = nat
  type MethodName = nat
  type Loc = nat
  datatype QF = Mut_f | Imm_f | RDM_f | RO_f
  datatype QC = Mut_c | Imm_c | RDM_c
  datatype A = Assignable | Final | RDA
  datatype Ty = Ty(q: Q, c: ClassName)
  type SEnv = seq<Ty>
  datatype Expr = ENull | EVar(x: Var) | EField(x: Var, f: Var)
  datatype Stmt = SSkip | SLocal(t: Ty, x: Var) | SVarAss(x: Var, e: Expr)
                | SFldWrite(x: Var, f: Var, y: Var)
                | SNew(x: Var, b: QC, c: ClassName, args: seq<Var>)
                | SCall(x: Var, m: MethodName, y: Var, args: seq<Var>)
                | SSeq(first: Stmt, second: Stmt)
  datatype FieldType = FieldType(a: A, q: QF, c: ClassName)
  datatype Field = Field(ft: FieldType, name: Var)
  datatype CtorBody = CtorBody(assignments: seq<(Var,Var)>)
  datatype CtorSig = CtorSig(b: QC, params: seq<Ty>)
  datatype Ctor = Ctor(sig: CtorSig)
  datatype MethodBody = MethodBody(code: Stmt, result: Var)
  datatype Scope = AbstractState | ConcreteState | ReadonlyState | TransitiveState
  predicate Readonly(s: Scope) { s == ReadonlyState || s == TransitiveState }
  predicate Strict(s: Scope) { s == ConcreteState || s == TransitiveState }
  datatype MethodSig = MethodSig(scope: Scope, ret: Ty, name: MethodName, recv: Ty, params: seq<Ty>)
  datatype Method = Method(sig: MethodSig, body: MethodBody)
  datatype ClassBody = ClassBody(fields: seq<Field>, ctor: Ctor, methods: seq<Method>)
  datatype ClassSig = ClassSig(b: QC, name: ClassName, parent: Opt<ClassName>)
  datatype Class = Class(sig: ClassSig, body: ClassBody)
  type CT = seq<Class>
  datatype Program = Program(classes: CT, main: Stmt)

  datatype QR = Mut_r | Imm_r
  datatype RT = RT(q: QR, c: ClassName)
  datatype Value = Null_a | Iot(loc: Loc)
  type Values = seq<Value>
  datatype REnv = REnv(vars: Values)
  function SetVars(r: REnv, vs: Values): REnv { REnv(vs) }
  datatype Obj = Obj(rt: RT, fields: Values)
  function SetFields(o: Obj, vs: Values): Obj { Obj(o.rt, vs) }
  type Heap = seq<Obj>
}
