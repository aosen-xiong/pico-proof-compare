module Typing {
  import opened Syntax
  import opened Pico
  import opened Helpers
  import opened Subtyping
  import opened ViewpointAdaptation

  ghost function FieldsAt(ct: CT, c: ClassName, n: nat): Opt<seq<Field>>
    decreases n
  {
    if c >= |ct| || ct[c].sig.parent.None? then Some([])
    else if n == 0 then None
    else match FieldsAt(ct,ct[c].sig.parent.item,n-1)
         case None => None
         case Some(fs) => Some(fs + ct[c].body.fields)
  }

  ghost predicate CollectFields(ct: CT, c: ClassName, fs: seq<Field>) {
    exists n: nat :: FieldsAt(ct,c,n) == Some(fs)
  }
  ghost predicate FieldLookup(ct: CT, c: ClassName, f: Var, fd: Field) {
    exists fs :: CollectFields(ct,c,fs) && gget(fs,f) == Some(fd)
  }
  ghost predicate sf_def_rel(ct: CT, c: ClassName, f: Var, fd: Field) {
    FieldLookup(ct,c,f,fd)
  }
  ghost predicate sf_assignability_rel(ct: CT, c: ClassName, f: Var, a: A) {
    exists fd :: FieldLookup(ct,c,f,fd) && fd.ft.a == a
  }
  ghost predicate sf_mutability_rel(ct: CT, c: ClassName, f: Var, q: QF) {
    exists fd :: FieldLookup(ct,c,f,fd) && fd.ft.q == q
  }

  lemma FieldsStable(ct: CT, c: ClassName, n: nat, k: nat)
    requires FieldsAt(ct,c,n).Some? && FieldsAt(ct,c,k).Some?
    ensures FieldsAt(ct,c,n) == FieldsAt(ct,c,k)
    decreases n
  {
    if c < |ct| && ct[c].sig.parent.Some? {
      assert n > 0 && k > 0;
      FieldsStable(ct,ct[c].sig.parent.item,n-1,k-1);
    }
  }
  lemma collect_fields_deterministic_rel(ct: CT, c: ClassName, fs: seq<Field>, gs: seq<Field>)
    requires CollectFields(ct,c,fs) && CollectFields(ct,c,gs)
    ensures fs == gs
  {
    var n: nat :| FieldsAt(ct,c,n) == Some(fs);
    var k: nat :| FieldsAt(ct,c,k) == Some(gs);
    FieldsStable(ct,c,n,k);
  }
  lemma field_lookup_deterministic_rel(ct: CT, c: ClassName, f: Var, a: Field, b: Field)
    requires FieldLookup(ct,c,f,a) && FieldLookup(ct,c,f,b)
    ensures a == b
  {
    var fs :| CollectFields(ct,c,fs) && gget(fs,f) == Some(a);
    var gs :| CollectFields(ct,c,gs) && gget(gs,f) == Some(b);
    collect_fields_deterministic_rel(ct,c,fs,gs);
  }
  lemma FieldsInherit(ct: CT, c: ClassName, p: ClassName, fs: seq<Field>)
    requires c < |ct| && ct[c].sig.parent == Some(p) && CollectFields(ct,p,fs)
    ensures CollectFields(ct,c,fs + ct[c].body.fields)
  {
    var n: nat :| FieldsAt(ct,p,n) == Some(fs);
    assert FieldsAt(ct,c,n+1) == Some(fs + ct[c].body.fields);
  }
  lemma field_inheritance_preserves_type(ct: CT, c: ClassName, p: ClassName, d: Class, f: Var, fd: Field)
    requires find_class(ct,c) == Some(d) && d.sig.parent == Some(p) && FieldLookup(ct,p,f,fd)
    ensures FieldLookup(ct,c,f,fd)
  {
    var fs :| CollectFields(ct,p,fs) && gget(fs,f) == Some(fd);
    FieldsInherit(ct,c,p,fs);
    assert gget(fs + d.body.fields,f) == Some(fd);
  }
  lemma FieldPath(ct: CT, c: ClassName, d: ClassName, path: seq<nat>, f: Var, fd: Field)
    requires Path(ct,c,d,path) && FieldLookup(ct,d,f,fd)
    ensures FieldLookup(ct,c,f,fd)
    decreases |path|
  {
    if |path| > 0 {
      FieldPath(ct,path[0],d,path[1..],f,fd);
      field_inheritance_preserves_type(ct,c,path[0],ct[c],f,fd);
    }
  }
  lemma field_inheritance_subtyping(ct: CT, c: ClassName, d: ClassName, f: Var, fd: Field)
    requires Base(ct,c,d) && FieldLookup(ct,d,f,fd)
    ensures FieldLookup(ct,c,f,fd)
  {
    var path :| Path(ct,c,d,path);
    FieldPath(ct,c,d,path,f,fd);
  }
  lemma sf_def_subtyping(ct: CT, c: ClassName, d: ClassName, f: Var, fd: Field)
    requires Base(ct,c,d) && sf_def_rel(ct,d,f,fd)
    ensures sf_def_rel(ct,c,f,fd)
  { field_inheritance_subtyping(ct,c,d,f,fd); }
  lemma sf_assignability_subtyping(ct: CT, c: ClassName, d: ClassName, f: Var, a: A)
    requires Base(ct,c,d) && sf_assignability_rel(ct,d,f,a)
    ensures sf_assignability_rel(ct,c,f,a)
  {
    var fd :| FieldLookup(ct,d,f,fd) && fd.ft.a == a;
    field_inheritance_subtyping(ct,c,d,f,fd);
  }
  lemma sf_assignability_deterministic_rel(ct: CT, c: ClassName, f: Var, a: A, b: A)
    requires sf_assignability_rel(ct,c,f,a) && sf_assignability_rel(ct,c,f,b)
    ensures a == b
  {
    var x :| FieldLookup(ct,c,f,x) && x.ft.a == a;
    var y :| FieldLookup(ct,c,f,y) && y.ft.a == b;
    field_lookup_deterministic_rel(ct,c,f,x,y);
  }

  ghost function constructor_def_lookup(ct: CT, c: ClassName): Opt<Ctor> {
    if c < |ct| then Some(ct[c].body.ctor) else None
  }
  ghost function constructor_sig_lookup(ct: CT, c: ClassName): Opt<CtorSig> {
    if c < |ct| then Some(ct[c].body.ctor.sig) else None
  }
  lemma constructor_def_lookup_dom(ct: CT, c: ClassName, ctor: Ctor)
    requires constructor_def_lookup(ct,c) == Some(ctor)
    ensures c < |ct|
  {}
  lemma constructor_sig_lookup_dom(ct: CT, c: ClassName, cs: CtorSig)
    requires constructor_sig_lookup(ct,c) == Some(cs)
    ensures c < |ct|
  {}
  lemma constructor_sig_lookup_implies_def(ct: CT, c: ClassName, cs: CtorSig)
    requires constructor_sig_lookup(ct,c) == Some(cs)
    ensures exists d :: constructor_def_lookup(ct,c) == Some(d) && d.sig == cs
  { assert constructor_def_lookup(ct,c) == Some(ct[c].body.ctor); }

  ghost function gget_method(ms: seq<Method>, m: MethodName): Opt<Method>
    decreases |ms|
  {
    if |ms| == 0 then None else if ms[0].sig.name == m then Some(ms[0])
    else gget_method(ms[1..],m)
  }
  ghost function Unshadowed(ps: seq<Method>, own: seq<Method>): seq<Method>
    decreases |ps|
  {
    if |ps| == 0 then [] else
      (if gget_method(own,ps[0].sig.name).None? then [ps[0]] else []) + Unshadowed(ps[1..],own)
  }
  ghost function Override(ps: seq<Method>, own: seq<Method>): seq<Method> {
    own + Unshadowed(ps,own)
  }
  ghost function MethodsAt(ct: CT, c: ClassName, n: nat): Opt<seq<Method>>
    decreases n
  {
    if c >= |ct| then Some([])
    else if ct[c].sig.parent.None? then Some(ct[c].body.methods)
    else var p := ct[c].sig.parent.item;
      if n == 0 || p >= |ct| || p >= ct[c].sig.name then None
      else match MethodsAt(ct,p,n-1)
           case None => None
           case Some(ps) => Some(Override(ps,ct[c].body.methods))
  }
  ghost predicate CollectMethods(ct: CT, c: ClassName, ms: seq<Method>) {
    exists n: nat :: MethodsAt(ct,c,n) == Some(ms)
  }
  ghost function Dispatch(ct: CT, c: ClassName, m: MethodName, n: nat): Opt<Method>
    decreases n
  {
    if c >= |ct| then None else
    var own := gget_method(ct[c].body.methods,m);
    if own.Some? || n == 0 || ct[c].sig.parent.None? then own
    else Dispatch(ct,ct[c].sig.parent.item,m,n-1)
  }
  ghost predicate FindMethodWithName(ct: CT, c: ClassName, m: MethodName, md: Method) {
    exists n: nat :: Dispatch(ct,c,m,n) == Some(md)
  }
  lemma gget_method_name_consistent(ms: seq<Method>, m: MethodName, md: Method)
    requires gget_method(ms,m) == Some(md)
    ensures md.sig.name == m && md in ms
    decreases |ms|
  {
    if ms[0].sig.name != m {
      gget_method_name_consistent(ms[1..],m,md);
      assert ms == [ms[0]] + ms[1..];
    }
  }
  lemma DispatchName(ct: CT, c: ClassName, m: MethodName, md: Method, n: nat)
    requires Dispatch(ct,c,m,n) == Some(md)
    ensures md.sig.name == m
    decreases n
  {
    if gget_method(ct[c].body.methods,m).Some? {
      gget_method_name_consistent(ct[c].body.methods,m,md);
    } else { DispatchName(ct,ct[c].sig.parent.item,m,md,n-1); }
  }
  lemma find_method_with_name_consistent(ct: CT, c: ClassName, m: MethodName, md: Method)
    requires FindMethodWithName(ct,c,m,md)
    ensures md.sig.name == m
  {
    var n: nat :| Dispatch(ct,c,m,n) == Some(md);
    DispatchName(ct,c,m,md,n);
  }
  lemma DispatchStable(ct: CT, c: ClassName, m: MethodName, n: nat, k: nat)
    requires Dispatch(ct,c,m,n).Some? && Dispatch(ct,c,m,k).Some?
    ensures Dispatch(ct,c,m,n) == Dispatch(ct,c,m,k)
    decreases n
  {
    if gget_method(ct[c].body.methods,m).None? {
      DispatchStable(ct,ct[c].sig.parent.item,m,n-1,k-1);
    }
  }
  lemma find_method_with_name_deterministic(ct: CT, c: ClassName, m: MethodName, x: Method, y: Method)
    requires FindMethodWithName(ct,c,m,x) && FindMethodWithName(ct,c,m,y)
    ensures x == y
  {
    var n: nat :| Dispatch(ct,c,m,n) == Some(x);
    var k: nat :| Dispatch(ct,c,m,k) == Some(y);
    DispatchStable(ct,c,m,n,k);
  }

  ghost predicate wf_stypeuse(ct: CT, q: Q, c: ClassName) {
    c < |ct| && Sub(vpa_mutability_bound(q,ct[c].sig.b),q)
  }
  ghost predicate wf_field(ct: CT, fd: Field) {
    wf_stypeuse(ct,Qf(fd.ft.q),fd.ft.c)
  }
  ghost predicate wf_senv(ct: CT, s: SEnv) {
    |s| > 0 && forall t :: t in s ==> wf_stypeuse(ct,t.q,t.c)
  }
  lemma senv_var_domain(ct: CT, s: SEnv, i: nat, t: Ty)
    requires wf_senv(ct,s) && static_getType(s,i) == Some(t)
    ensures t.c < |ct|
  { assert t in s; }

  ghost function FieldView(mt: Scope, q: Q, fd: Field): Ty {
    Ty(if Readonly(mt) then vpa_mutability_stype_fld_readonly_state(q,fd.ft.q)
       else vpa_mutability_stype_fld_abstract_state(q,fd.ft.q),fd.ft.c)
  }
  ghost function CallView(mt: Scope, recv: Ty, t: Ty): Ty {
    if Readonly(mt) then vpa_mutability_tt_readonly_state(recv,t)
    else vpa_mutability_tt_abstract_state(recv,t)
  }
  ghost predicate expr_has_type(ct: CT, s: SEnv, mt: Scope, e: Expr, t: Ty) {
    wf_senv(ct,s) &&
    match e
    case ENull => t.c < |ct|
    case EVar(x) => static_getType(s,x) == Some(t)
    case EField(x,f) => x < |s| && (exists fd ::
      FieldLookup(ct,s[x].c,f,fd) &&
      t == FieldView(mt,s[x].q,fd))
  }
  ghost function Adapt(b: QC, t: Ty): Ty {
    Ty(vpa_mutability_qq_abstract_state(Qc(b),t.q),t.c)
  }
  ghost predicate method_override_compatible(ct: CT, b: QC, child: MethodSig, parent: MethodSig) {
    child.name == parent.name && child.scope == parent.scope &&
    Qualified(ct,child.ret,Adapt(b,parent.ret)) &&
    Forall2((p: Ty, t: Ty) => Qualified(ct,Adapt(b,p),t),parent.params,child.params) &&
    Sub(Adapt(b,parent.recv).q,child.recv.q)
  }
  ghost predicate Step(ct: CT, x: MethodSig, y: MethodSig) {
    x.recv.c < |ct| && Base(ct,x.recv.c,y.recv.c) && wf_senv(ct,[x.recv] + x.params) &&
      method_override_compatible(ct,ct[x.recv.c].sig.b,x,y)
  }
  ghost predicate Chain(ct: CT, x: MethodSig, y: MethodSig, rest: seq<MethodSig>)
    decreases |rest|
  {
    if |rest| == 0 then x == y else Step(ct,x,rest[0]) && Chain(ct,rest[0],y,rest[1..])
  }
  ghost predicate Refines(ct: CT, x: MethodSig, y: MethodSig) {
    exists rest :: Chain(ct,x,y,rest)
  }
  predicate Nonmutable(q: Q) { q == RO || q == Lost || q == RDM || q == Imm }
  ghost predicate SafeRoots(ms: MethodSig) {
    Nonmutable(ms.recv.q) && forall t :: t in ms.params ==> Nonmutable(t.q)
  }
  ghost predicate CallScope(mt: Scope, target: Scope) {
    if Readonly(mt) then Readonly(target) && ScopeSub(target,mt)
    else mt == AbstractState || ScopeSub(target,ConcreteState)
  }
  ghost predicate ReceiverOK(ct: CT, mt: Scope, t: Ty, recv: Ty) {
    Qualified(ct,t,CallView(mt,t,recv)) ||
    (t.q == RO && recv.q == RDM && Base(ct,t.c,recv.c))
  }
  ghost predicate stmt_typing(ct: CT, s: SEnv, mt: Scope, st: Stmt, out: SEnv)
    decreases st
  {
    wf_senv(ct,s) &&
    match st
    case SSkip => s == out
    case SLocal(t,x) => wf_stypeuse(ct,t.q,t.c) && x == |s| && out == s + [t]
    case SVarAss(x,e) => x != 0 && x < |s| && out == s &&
      exists t :: expr_has_type(ct,s,mt,e,t) && Qualified(ct,t,s[x])
    case SFldWrite(x,f,y) => x < |s| && y < |s| && out == s &&
      exists fd, a :: FieldLookup(ct,s[x].c,f,fd) && sf_assignability_rel(ct,s[x].c,f,a) &&
        Qualified(ct,s[y],FieldView(mt,s[x].q,fd)) &&
        (if Strict(mt) then vpa_assignability_cs_ts(s[x].q,a)
         else vpa_assignability(s[x].q,a)) == Assignable
    case SNew(x,b,c,args) => 0 < x < |s| && out == s &&
      exists ts, cs :: static_getType_list(s,args) == Some(ts) &&
        constructor_sig_lookup(ct,c) == Some(cs) &&
        vpa_mutability_bound(Qc(b),cs.b) == Qc(b) &&
        Forall2((t: Ty, p: Ty) => Qualified(ct,t,Adapt(b,p)),ts,cs.params) &&
        Qualified(ct,Ty(Qc(b),c),s[x])
    case SCall(x,m,y,args) => 0 < x < |s| && y < |s| && out == s &&
      exists ts, md :: static_getType_list(s,args) == Some(ts) &&
        FindMethodWithName(ct,s[y].c,m,md) &&
        Qualified(ct,CallView(mt,s[y],md.sig.ret),s[x]) &&
        ReceiverOK(ct,mt,s[y],md.sig.recv) &&
        Forall2((t: Ty, p: Ty) => Qualified(ct,t,CallView(mt,s[y],p)),ts,md.sig.params) &&
        CallScope(mt,md.sig.scope)
    case SSeq(a,b) => exists mid :: stmt_typing(ct,s,mt,a,mid) && stmt_typing(ct,mid,mt,b,out)
  }
  lemma stmt_typing_wf_env(ct: CT, s: SEnv, mt: Scope, st: Stmt, out: SEnv)
    requires stmt_typing(ct,s,mt,st,out)
    ensures wf_senv(ct,s)
  {}

  ghost predicate wf_constructor_object(ct: CT, c: ClassName, ctor: Ctor) {
    parent_lookup(ct,c) == None && constructor_def_lookup(ct,c) == Some(ctor) &&
    bound(ct,c) == Some(ctor.sig.b) && ctor.sig.params == [] && CollectFields(ct,c,[])
  }
  ghost predicate wf_constructor(ct: CT, c: ClassName, cs: CtorSig) {
    bound(ct,c) == Some(cs.b) &&
    (forall t :: t in cs.params ==> wf_stypeuse(ct,t.q,t.c)) &&
    exists fs :: CollectFields(ct,c,fs) && |cs.params| == |fs| &&
      Forall2((t: Ty, fd: Field) => Qualified(ct,Adapt(cs.b,t),
        Ty(vpa_mutability_constructor_fld(cs.b,fd.ft.q),fd.ft.c)),cs.params,fs)
  }
  ghost predicate wf_method(ct: CT, c: ClassName, md: Method) {
    var ms := md.sig;
    wf_stypeuse(ct,ms.ret.q,ms.ret.c) && ms.recv.c == c &&
    (Readonly(ms.scope) ==> SafeRoots(ms)) &&
    (forall d, p, b, parent :: (find_class(ct,c) == Some(d) && d.sig.parent == Some(p) &&
      bound(ct,c) == Some(b) && FindMethodWithName(ct,p,ms.name,parent)) ==>
        method_override_compatible(ct,b,ms,parent.sig)) &&
    exists out :: stmt_typing(ct,[ms.recv] + ms.params,ms.scope,md.body.code,out) &&
      md.body.result < |out| && Qualified(ct,out[md.body.result],ms.ret)
  }
  lemma wf_method_receiver_class(ct: CT, c: ClassName, md: Method)
    requires wf_method(ct,c,md)
    ensures md.sig.recv.c == c
  {}
  lemma wf_method_readonly_roots(ct: CT, c: ClassName, md: Method)
    requires wf_method(ct,c,md) && Readonly(md.sig.scope)
    ensures SafeRoots(md.sig)
  {}
  ghost predicate UniqueNames(ms: seq<Method>) {
    forall i,j :: 0 <= i < j < |ms| ==> ms[i].sig.name != ms[j].sig.name
  }
  ghost predicate wf_class(ct: CT, d: Class) {
    var c := d.sig.name;
    UniqueNames(d.body.methods) &&
    (if d.sig.parent.None? then
      d.sig.b == RDM_c && d.body.fields == [] && d.body.methods == [] &&
      wf_constructor_object(ct,c,d.body.ctor)
    else var p := d.sig.parent.item;
      p < c && wf_constructor(ct,c,d.body.ctor.sig) &&
      (forall md :: md in d.body.methods ==> wf_method(ct,c,md)) &&
      (if p < |ct| then
        (d.sig.b == ct[p].sig.b || ct[p].sig.b == RDM_c) &&
        exists fs :: CollectFields(ct,c,fs) && (forall fd :: fd in fs ==> wf_field(ct,fd))
       else CollectFields(ct,c,[])))
  }
  ghost predicate wf_class_table(ct: CT) {
    |ct| > 0 && ct[0].sig.parent.None? &&
    forall i :: 0 <= i < |ct| ==> (wf_class(ct,ct[i]) && ct[i].sig.name == i &&
      (i > 0 ==> ct[i].sig.parent.Some?))
  }
  lemma find_class_cname_consistent(ct: CT, i: nat, d: Class)
    requires wf_class_table(ct) && find_class(ct,i) == Some(d)
    ensures d.sig.name == i
  { assert ct[i] == d; }
  lemma parent_implies_strict_ordering(ct: CT, c: ClassName, d: ClassName, dc: Class)
    requires wf_class_table(ct) && c < |ct| && find_class(ct,c) == Some(dc) && dc.sig.parent == Some(d)
    ensures d < c
  { assert wf_class(ct,ct[c]); }
  lemma collect_fields_exists(ct: CT, c: ClassName)
    requires wf_class_table(ct) && c < |ct|
    ensures exists fs :: CollectFields(ct,c,fs)
    decreases c
  {
    if ct[c].sig.parent.None? {
      assert FieldsAt(ct,c,0) == Some([]);
      assert CollectFields(ct,c,[]);
    } else {
      var p := ct[c].sig.parent.item;
      parent_implies_strict_ordering(ct,c,p,ct[c]);
      collect_fields_exists(ct,p);
      var fs :| CollectFields(ct,p,fs);
      FieldsInherit(ct,c,p,fs);
    }
  }

  lemma find_overriding_method_deterministic(ct: CT, c: ClassName, m: MethodName, x: Method, y: Method)
    requires wf_class_table(ct) && c < |ct|
    requires FindMethodWithName(ct,c,m,x) && FindMethodWithName(ct,c,m,y)
    ensures x == y
  { find_method_with_name_deterministic(ct,c,m,x,y); }

  lemma method_lookup_wf_class(ct: CT, c: ClassName, md: Method, dc: Class)
    requires wf_class_table(ct) && c < |ct| && find_class(ct,c) == Some(dc) && md in dc.body.methods
    ensures wf_method(ct,c,md)
  { assert wf_class(ct,ct[c]); }

  lemma DeclaringClass(ct: CT, c: ClassName, m: MethodName, md: Method, n: nat)
      returns (d: ClassName)
    requires wf_class_table(ct) && Dispatch(ct,c,m,n) == Some(md)
    ensures d < |ct| && Base(ct,c,d) && md in ct[d].body.methods && wf_method(ct,d,md)
    decreases n
  {
    if gget_method(ct[c].body.methods,m).Some? {
      d := c;
      base_refl(ct,c);
      gget_method_name_consistent(ct[c].body.methods,m,md);
      method_lookup_wf_class(ct,c,md,ct[c]);
    } else {
      var p := ct[c].sig.parent.item;
      d := DeclaringClass(ct,p,m,md,n-1);
      base_subtype_domain(ct,p,d);
      base_extends(ct,c,p);
      base_trans(ct,c,p,d);
    }
  }
  lemma method_lookup_in_wellformed_inherited(ct: CT, c: ClassName, m: MethodName, md: Method)
    requires wf_class_table(ct) && c < |ct| && FindMethodWithName(ct,c,m,md)
    ensures exists d: nat, dc :: (Base(ct,c,d) && find_class(ct,d) == Some(dc) &&
      md in dc.body.methods && wf_method(ct,d,md))
  {
    var n: nat :| Dispatch(ct,c,m,n) == Some(md);
    var d := DeclaringClass(ct,c,m,md,n);
    assert find_class(ct,d) == Some(ct[d]);
  }
  lemma LookupPath(ct: CT, c: ClassName, d: ClassName, path: seq<nat>, m: MethodName, md: Method)
      returns (found: Method)
    requires Path(ct,c,d,path) && FindMethodWithName(ct,d,m,md)
    ensures FindMethodWithName(ct,c,m,found)
    decreases |path|
  {
    if |path| == 0 {
      found := md;
    } else if gget_method(ct[c].body.methods,m).Some? {
      found := gget_method(ct[c].body.methods,m).item;
      assert Dispatch(ct,c,m,0) == Some(found);
    } else {
      found := LookupPath(ct,path[0],d,path[1..],m,md);
      var n: nat :| Dispatch(ct,path[0],m,n) == Some(found);
      assert Dispatch(ct,c,m,n+1) == Some(found);
    }
  }
  lemma method_inheritance_exists(ct: CT, c: ClassName, d: ClassName, m: MethodName, md: Method)
    requires wf_class_table(ct) && Base(ct,c,d) && FindMethodWithName(ct,d,m,md)
    ensures exists found :: FindMethodWithName(ct,c,m,found)
  {
    var path :| Path(ct,c,d,path);
    var found := LookupPath(ct,c,d,path,m,md);
  }

  lemma OverrideStep(ct: CT, c: ClassName, p: ClassName, m: MethodName, x: Method, y: Method)
    requires wf_class_table(ct) && c < |ct| && p < |ct| && ct[c].sig.parent == Some(p)
    requires gget_method(ct[c].body.methods,m) == Some(x) && FindMethodWithName(ct,p,m,y)
    ensures Step(ct,x.sig,y.sig)
  {
    gget_method_name_consistent(ct[c].body.methods,m,x);
    method_lookup_wf_class(ct,c,x,ct[c]);
    var n: nat :| Dispatch(ct,p,m,n) == Some(y);
    var d := DeclaringClass(ct,p,m,y,n);
    wf_method_receiver_class(ct,d,y);
    wf_method_receiver_class(ct,c,x);
    base_extends(ct,c,p);
    base_trans(ct,c,p,d);
    assert find_class(ct,c) == Some(ct[c]);
    assert bound(ct,c) == Some(ct[c].sig.b);
    assert method_override_compatible(ct,ct[c].sig.b,x.sig,y.sig);
    var out :| stmt_typing(ct,[x.sig.recv]+x.sig.params,x.sig.scope,x.body.code,out) &&
      x.body.result < |out| && Qualified(ct,out[x.body.result],x.sig.ret);
    stmt_typing_wf_env(ct,[x.sig.recv]+x.sig.params,x.sig.scope,x.body.code,out);
  }

  lemma RefinementPath(ct: CT, c: ClassName, d: ClassName, path: seq<nat>, m: MethodName,
                       x: Method, y: Method) returns (rest: seq<MethodSig>)
    requires wf_class_table(ct) && Path(ct,c,d,path)
    requires FindMethodWithName(ct,c,m,x) && FindMethodWithName(ct,d,m,y)
    ensures Chain(ct,x.sig,y.sig,rest)
    decreases |path|
  {
    if |path| == 0 {
      find_method_with_name_deterministic(ct,c,m,x,y);
      rest := [];
    } else {
      var p := path[0];
      var z := LookupPath(ct,p,d,path[1..],m,y);
      var tail := RefinementPath(ct,p,d,path[1..],m,z,y);
      var n: nat :| Dispatch(ct,c,m,n) == Some(x);
      if gget_method(ct[c].body.methods,m).Some? {
        assert p < |ct|;
        OverrideStep(ct,c,p,m,x,z);
        rest := [z.sig]+tail;
        assert rest[1..] == tail;
      } else {
        assert Dispatch(ct,p,m,n-1) == Some(x);
        assert FindMethodWithName(ct,p,m,x);
        find_method_with_name_deterministic(ct,p,m,x,z);
        rest := tail;
      }
    }
  }
  lemma method_signature_refines_subtype(ct: CT, c: ClassName, d: ClassName, m: MethodName,
                                         x: Method, y: Method)
    requires wf_class_table(ct) && Base(ct,c,d)
    requires FindMethodWithName(ct,c,m,x) && FindMethodWithName(ct,d,m,y)
    ensures Refines(ct,x.sig,y.sig)
  {
    var path :| Path(ct,c,d,path);
    var rest := RefinementPath(ct,c,d,path,m,x,y);
  }

  predicate MutRO(q: Q) { q == Mut || q == RO }
  predicate RdmRO(q: Q) { q == RDM || q == RO }
  predicate RDMBot(q: Q) { q == RDM || q == Bot }
  predicate Concrete(q: Q) { q == Mut || q == Imm || q == RDM || q == Bot }
  predicate MutBot(q: Q) { q == Mut || q == Bot }
  predicate ImmBot(q: Q) { q == Imm || q == Bot }
  lemma override_qualifier_rdm_or_bot_backwards(b: QC, p: Q, q: Q)
    requires Sub(vpa_mutability_qq_abstract_state(Qc(b),p),q) && RDMBot(q)
    ensures RDMBot(p)
  {}
  lemma override_parameter_rdm_or_bot_backwards(ct: CT, b: QC, p: Ty, q: Ty)
    requires Qualified(ct,Adapt(b,p),q) && RDMBot(q.q)
    ensures RDMBot(p.q)
  {}
  lemma override_parameter_bot_backwards(ct: CT, b: QC, p: Ty, q: Ty)
    requires Qualified(ct,Adapt(b,p),q) && q.q == Bot
    ensures p.q == Bot
  {}
  lemma override_rdm_return_to_mut_rdm_parameter_requires_parent_bot(ct: CT, b: QC,
          cr: Ty, pr: Ty, cp: Ty, pp: Ty)
    requires Qualified(ct,cr,Adapt(b,pr)) && pr.q == RDM && cr.q == Mut
    requires Qualified(ct,Adapt(b,pp),cp) && cp.q == RDM
    ensures pp.q == Bot
  {}
  lemma override_return_concrete_or_rdm_or_bot(b: QC, child: Q, parent: Q)
    requires Sub(child,vpa_mutability_qq_abstract_state(Qc(b),parent)) && Concrete(parent)
    ensures Concrete(child)
  {}
  lemma override_return_bot(b: QC, child: Q)
    requires Sub(child,vpa_mutability_qq_abstract_state(Qc(b),Bot))
    ensures child == Bot
  {}
  lemma override_return_mut_or_bot(b: QC, child: Q)
    requires Sub(child,vpa_mutability_qq_abstract_state(Qc(b),Mut))
    ensures MutBot(child)
  {}
  lemma subtype_mut_or_bot(ct: CT, x: Ty, y: Ty)
    requires Qualified(ct,x,y) && y.q == Mut
    ensures MutBot(x.q)
  {}
  lemma subtype_concrete_or_rdm_or_bot(ct: CT, x: Ty, y: Ty)
    requires Qualified(ct,x,y) && Concrete(y.q)
    ensures Concrete(x.q)
  {}

  // A single induction keeps the intermediate receiver and result facts together.
  lemma ChainFacts(ct: CT, x: MethodSig, y: MethodSig, rest: seq<MethodSig>)
    requires Chain(ct,x,y,rest)
    ensures x.scope == y.scope
    ensures |x.params| == |y.params|
    ensures (y.recv.q == RO) ==> (x.recv.q == RO)
    ensures (y.recv.q == Mut) ==> (MutRO(x.recv.q))
    ensures (RDMBot(x.recv.q)) ==> (RDMBot(y.recv.q))
    ensures (Concrete(y.ret.q)) ==> (Concrete(x.ret.q))
    ensures (y.ret.q == Bot) ==> (x.ret.q == Bot)
    ensures (y.ret.q == Mut) ==> (MutBot(x.ret.q))
    ensures (y.ret.q == Imm) ==> (ImmBot(x.ret.q))
    ensures (y.ret.q == RDM && RdmRO(y.recv.q)) ==> ((x.ret.q == Mut ==> MutRO(x.recv.q)) && (x.ret.q == RDM ==> RdmRO(x.recv.q)))
    ensures (x.recv.c < |ct|) ==> (Base(ct,x.recv.c,y.recv.c))
    decreases |rest|
  {
    if |rest| > 0 {
      var z := rest[0];
      ChainFacts(ct,z,y,rest[1..]);
      var b := ct[x.recv.c].sig.b;
      assert method_override_compatible(ct,b,x,z);
      assert Sub(x.ret.q,Adapt(b,z.ret).q);
      assert Sub(Adapt(b,z.recv).q,x.recv.q);
      assert |x.params| == |z.params|;
      base_subtype_domain(ct,x.recv.c,z.recv.c);
      base_trans(ct,x.recv.c,z.recv.c,y.recv.c);
    } else if x.recv.c < |ct| { base_refl(ct,x.recv.c); }
  }

  lemma method_signature_refinement_scope_eq(ct: CT, x: MethodSig, y: MethodSig)
    requires Refines(ct,x,y)
    ensures x.scope == y.scope
  {
    var rest :| Chain(ct,x,y,rest);
    ChainFacts(ct,x,y,rest);
  }
  lemma method_signature_refinement_params_length(ct: CT, x: MethodSig, y: MethodSig)
    requires Refines(ct,x,y)
    ensures |x.params| == |y.params|
  {
    var rest :| Chain(ct,x,y,rest);
    ChainFacts(ct,x,y,rest);
  }
  lemma method_signature_refinement_ro_receiver(ct: CT, x: MethodSig, y: MethodSig)
    requires Refines(ct,x,y) && y.recv.q == RO
    ensures x.recv.q == RO
  {
    var rest :| Chain(ct,x,y,rest);
    ChainFacts(ct,x,y,rest);
  }
  lemma method_signature_refinement_mut_receiver(ct: CT, x: MethodSig, y: MethodSig)
    requires Refines(ct,x,y) && y.recv.q == Mut
    ensures MutRO(x.recv.q)
  {
    var rest :| Chain(ct,x,y,rest);
    ChainFacts(ct,x,y,rest);
  }
  lemma method_signature_refinement_receiver_rdm_or_bot(ct: CT, x: MethodSig, y: MethodSig)
    requires Refines(ct,x,y) && RDMBot(x.recv.q)
    ensures RDMBot(y.recv.q)
  {
    var rest :| Chain(ct,x,y,rest);
    ChainFacts(ct,x,y,rest);
  }
  lemma method_signature_refinement_return_concrete_or_rdm_or_bot(ct: CT, x: MethodSig, y: MethodSig)
    requires Refines(ct,x,y) && Concrete(y.ret.q)
    ensures Concrete(x.ret.q)
  {
    var rest :| Chain(ct,x,y,rest);
    ChainFacts(ct,x,y,rest);
  }
  lemma method_signature_refinement_return_bot(ct: CT, x: MethodSig, y: MethodSig)
    requires Refines(ct,x,y) && y.ret.q == Bot
    ensures x.ret.q == Bot
  {
    var rest :| Chain(ct,x,y,rest);
    ChainFacts(ct,x,y,rest);
  }
  lemma method_signature_refinement_return_mut_or_bot(ct: CT, x: MethodSig, y: MethodSig)
    requires Refines(ct,x,y) && y.ret.q == Mut
    ensures MutBot(x.ret.q)
  {
    var rest :| Chain(ct,x,y,rest);
    ChainFacts(ct,x,y,rest);
  }
  lemma method_signature_refinement_return_imm_or_bot(ct: CT, x: MethodSig, y: MethodSig)
    requires Refines(ct,x,y) && y.ret.q == Imm
    ensures ImmBot(x.ret.q)
  {
    var rest :| Chain(ct,x,y,rest);
    ChainFacts(ct,x,y,rest);
  }
  lemma method_signature_refinement_from_rdm_receiver_shape(ct: CT, x: MethodSig, y: MethodSig)
    requires Refines(ct,x,y) && y.ret.q == RDM && RdmRO(y.recv.q)
    ensures (x.ret.q == Mut ==> MutRO(x.recv.q)) && (x.ret.q == RDM ==> RdmRO(x.recv.q))
  {
    var rest :| Chain(ct,x,y,rest);
    ChainFacts(ct,x,y,rest);
  }
  lemma method_signature_refinement_receiver_base(ct: CT, x: MethodSig, y: MethodSig)
    requires Refines(ct,x,y) && x.recv.c < |ct|
    ensures Base(ct,x.recv.c,y.recv.c)
  {
    var rest :| Chain(ct,x,y,rest);
    ChainFacts(ct,x,y,rest);
  }
  lemma method_signature_refinement_mut_from_rdm_has_ro_receiver(ct: CT, x: MethodSig, y: MethodSig)
    requires Refines(ct,x,y) && SafeRoots(x) && y.ret.q == RDM && RdmRO(y.recv.q) && x.ret.q == Mut
    ensures x.recv.q == RO
  { method_signature_refinement_from_rdm_receiver_shape(ct,x,y); }

  lemma ParamFacts(ct: CT, x: MethodSig, y: MethodSig, rest: seq<MethodSig>, i: nat)
    requires Chain(ct,x,y,rest) && i < |x.params|
    ensures i < |y.params|
    ensures RDMBot(x.params[i].q) ==> RDMBot(y.params[i].q)
    ensures x.params[i].q == Bot ==> y.params[i].q == Bot
    ensures y.ret.q == RDM && x.ret.q == Mut && x.params[i].q == RDM ==> y.params[i].q == Bot
    decreases |rest|
  {
    if |rest| > 0 {
      var z := rest[0];
      var b := ct[x.recv.c].sig.b;
      assert method_override_compatible(ct,b,x,z);
      assert |x.params| == |z.params|;
      assert Qualified(ct,Adapt(b,z.params[i]),x.params[i]);
      assert Qualified(ct,x.ret,Adapt(b,z.ret));
      ChainFacts(ct,z,y,rest[1..]);
      ParamFacts(ct,z,y,rest[1..],i);
    }
  }

  lemma method_signature_refinement_parameter_rdm_or_bot(ct: CT, x: MethodSig, y: MethodSig,
      i: nat, a: Ty, b: Ty)
    requires Refines(ct,x,y) && gget(x.params,i) == Some(a) && gget(y.params,i) == Some(b)
    requires RDMBot(a.q)
    ensures RDMBot(b.q)
  {
    var rest :| Chain(ct,x,y,rest);
    ParamFacts(ct,x,y,rest,i);
  }
  lemma method_signature_refinement_parameter_bot_backwards(ct: CT, x: MethodSig, y: MethodSig,
      i: nat, a: Ty, b: Ty)
    requires Refines(ct,x,y) && gget(x.params,i) == Some(a) && gget(y.params,i) == Some(b)
    requires a.q == Bot
    ensures b.q == Bot
  {
    var rest :| Chain(ct,x,y,rest);
    ParamFacts(ct,x,y,rest,i);
  }
  lemma method_signature_refinement_mut_return_rdm_parameter_parent_bot(ct: CT, x: MethodSig, y: MethodSig,
      i: nat, a: Ty, b: Ty)
    requires Refines(ct,x,y) && gget(x.params,i) == Some(a) && gget(y.params,i) == Some(b)
    requires y.ret.q == RDM && x.ret.q == Mut && a.q == RDM
    ensures b.q == Bot
  {
    var rest :| Chain(ct,x,y,rest);
    ParamFacts(ct,x,y,rest,i);
  }
}
