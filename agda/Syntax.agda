module Syntax where

open import Qualifiers public hiding (m; i; r; o; b)
open import Agda.Builtin.Nat public using (Nat; zero; suc)
open import Agda.Builtin.List public
open import Agda.Builtin.Maybe public
open import Agda.Builtin.Sigma public using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality public

Var MethodName ClassName Loc : Set
Var = Nat
MethodName = Nat
ClassName = Nat
Loc = Nat

data QF : Set where mutF immF rdmF roF : QF
data QC : Set where mutC immC rdmC : QC
data A : Set where assignable final rda : A
data QR : Set where mutR immR : QR

record Ty : Set where
  constructor ty
  field qual : Q
        cls : ClassName

SEnv : Set
SEnv = List Ty

data Expr : Set where
  null : Expr
  variableAt : Var → Expr
  fieldAt : Var → Var → Expr

data Stmt : Set where
  skip : Stmt
  local : Ty → Var → Stmt
  assign : Var → Expr → Stmt
  write : Var → Var → Var → Stmt
  new : Var → QC → ClassName → List Var → Stmt
  call : Var → MethodName → Var → List Var → Stmt
  seq : Stmt → Stmt → Stmt

data Scope : Set where abstractS concreteS readonlyS transitiveS : Scope
data Readonly : Scope → Set where
  rs : Readonly readonlyS
  ts : Readonly transitiveS
data Strict : Scope → Set where
  cs : Strict concreteS
  ts : Strict transitiveS

record FieldType : Set where
  constructor ft
  field mode : A
        mutability : QF
        cls : ClassName

record Field : Set where
  constructor fld
  field kind : FieldType
        name : Var

record CtorBody : Set where
  constructor ctorBody
  field assignments : List (Σ Var (λ _ → Var))

record CtorSig : Set where
  constructor ctorSig
  field bound : QC
        params : SEnv

record Ctor : Set where
  constructor ctor
  field sig : CtorSig

record MethodBody : Set where
  constructor methodBody
  field code : Stmt
        result : Var

record MethodSig : Set where
  constructor methodSig
  field scope : Scope
        ret : Ty
        name : MethodName
        recv : Ty
        params : SEnv

record Method : Set where
  constructor method
  field sig : MethodSig
        body : MethodBody

record ClassBody : Set where
  constructor classBody
  field fields : List Field
        init : Ctor
        methods : List Method

record ClassSig : Set where
  constructor classSig
  field bound : QC
        name : ClassName
        parent : Maybe ClassName

record Class : Set where
  constructor classDef
  field sig : ClassSig
        body : ClassBody

record Program : Set where
  constructor program
  field classes : List Class
        main : Stmt

record RT : Set where
  constructor rt
  field qual : QR
        cls : ClassName

CT : Set
CT = List Class

data Value : Set where
  nullV : Value
  ref : Loc → Value
record REnv : Set where
  constructor env
  field vars : List Value
record Obj : Set where
  constructor obj
  field typeOf : RT
        fields : List Value
Heap : Set
Heap = List Obj

setVars : REnv → List Value → REnv
setVars _ = env
setFields : Obj → List Value → Obj
setFields o = obj (Obj.typeOf o)
