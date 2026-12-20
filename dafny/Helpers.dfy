module Helpers {
  import opened Syntax

  ghost function gget<T>(xs: seq<T>, i: nat): Opt<T> {
    if i < |xs| then Some(xs[i]) else None
  }
  ghost function runtime_getObj(h: Heap, i: Loc): Opt<Obj> { gget(h,i) }
  ghost function getVal(vs: Values, i: Loc): Opt<Value> { gget(vs,i) }
  ghost function runtime_getVal(r: REnv, i: Loc): Opt<Value> { getVal(r.vars,i) }
  ghost function static_getType(s: SEnv, i: Loc): Opt<Ty> { gget(s,i) }
  ghost function find_class(ct: CT, c: ClassName): Opt<Class> { gget(ct,c) }
  ghost function bound(ct: CT, c: ClassName): Opt<QC> {
    if c < |ct| then Some(ct[c].sig.b) else None
  }

  ghost function mapM<T,U>(f: T -> Opt<U>, xs: seq<T>): Opt<seq<U>> {
    if forall i :: 0 <= i < |xs| ==> f(xs[i]).Some?
    then Some(seq(|xs|, i requires 0 <= i < |xs| => f(xs[i]).item))
    else None
  }
  ghost function static_getType_list(s: SEnv, args: seq<Loc>): Opt<SEnv> {
    mapM((i: Loc) => static_getType(s,i), args)
  }
  ghost function runtime_lookup_list(r: REnv, args: seq<Loc>): Opt<Values> {
    mapM((i: Loc) => runtime_getVal(r,i), args)
  }
  ghost predicate Forall<T>(p: T -> bool, xs: seq<T>) {
    forall x :: x in xs ==> p(x)
  }
  ghost predicate Forall2<T,U>(p: (T,U) -> bool, xs: seq<T>, ys: seq<U>) {
    |xs| == |ys| && forall i :: 0 <= i < |xs| ==> p(xs[i],ys[i])
  }
  ghost predicate forallb2<T,U>(p: (T,U) -> bool, xs: seq<T>, ys: seq<U>) {
    Forall2(p,xs,ys)
  }
  ghost function update<T>(i: nat, v: T, xs: seq<T>): seq<T> {
    if i < |xs| then xs[i := v] else xs
  }
  ghost function update_r_env_value(r: REnv, i: Loc, v: Value): REnv {
    REnv(update(i,v,r.vars))
  }

  lemma static_getType_list_preserves_length(s: SEnv, args: seq<Loc>, ts: SEnv)
    requires static_getType_list(s,args) == Some(ts)
    ensures |ts| == |args|
  {}

  lemma update_same<T>(p: nat, v: T, xs: seq<T>)
    requires p < |xs|
    ensures gget(update(p,v,xs),p) == Some(v)
  {}
  lemma update_diff<T>(p: nat, j: nat, v: T, xs: seq<T>)
    requires p != j
    ensures gget(update(p,v,xs),j) == gget(xs,j)
  {}
  lemma update_length<T>(p: nat, v: T, xs: seq<T>)
    ensures |update(p,v,xs)| == |xs|
  {}

  lemma gget_dom<T>(r: seq<T>, i: nat, v: T)
    requires gget(r,i) == Some(v)
    ensures i < |r|
  {}
  lemma gget_not_dom<T>(r: seq<T>, i: nat)
    requires gget(r,i) == None
    ensures i >= |r|
  {}

  lemma runtime_getObj_dom(r: Heap, i: nat, v: Obj)
    requires runtime_getObj(r,i) == Some(v)
    ensures i < |r|
  {}
  lemma runtime_getObj_not_dom(r: Heap, i: nat)
    requires runtime_getObj(r,i) == None
    ensures i >= |r|
  {}
  lemma runtime_getObj_update_same(r: Heap, i: Loc, v: Obj)
    requires i < |r|
    ensures runtime_getObj(update(i,v,r),i) == Some(v)
  { update_same(i,v,r); }
  lemma runtime_getObj_update_diff(r: Heap, i: Loc, j: Loc, v: Obj)
    requires i != j
    ensures runtime_getObj(update(i,v,r),j) == runtime_getObj(r,j)
  { update_diff(i,j,v,r); }
  lemma runtime_getObj_last(r: Heap, v: Obj)
    ensures runtime_getObj(r + [v],|r|) == Some(v)
  { assert (r + [v])[|r|] == v; }
  lemma runtime_getObj_last2(r: Heap, v: Obj, i: Loc)
    requires i < |r|
    ensures runtime_getObj(r + [v],i) == runtime_getObj(r,i)
  { assert (r + [v])[i] == r[i]; }

  lemma getVal_dom(r: Values, i: nat, v: Value)
    requires getVal(r,i) == Some(v)
    ensures i < |r|
  {}
  lemma getVal_not_dom(r: Values, i: nat)
    requires getVal(r,i) == None
    ensures i >= |r|
  {}

  lemma runtime_getVal_dom(r: REnv, i: nat, v: Value)
    requires runtime_getVal(r,i) == Some(v)
    ensures i < |r.vars|
  {}
  lemma runtime_getVal_not_dom(r: REnv, i: nat)
    requires runtime_getVal(r,i) == None
    ensures i >= |r.vars|
  {}
  lemma runtime_getVal_update_same(r: REnv, i: Loc, v: Value)
    requires i < |r.vars|
    ensures runtime_getVal(update_r_env_value(r,i,v),i) == Some(v)
  { update_same(i,v,r.vars); }
  lemma runtime_getVal_update_diff(r: REnv, i: Loc, j: Loc, v: Value)
    requires i != j
    ensures runtime_getVal(update_r_env_value(r,i,v),j) == runtime_getVal(r,j)
  { update_diff(i,j,v,r.vars); }
  lemma runtime_getVal_last(r: REnv, v: Value)
    ensures runtime_getVal(SetVars(r,r.vars + [v]),|r.vars|) == Some(v)
  { assert (r.vars + [v])[|r.vars|] == v; }
  lemma runtime_getVal_last2(r: REnv, v: Value, i: Loc)
    requires i < |r.vars|
    ensures runtime_getVal(SetVars(r,r.vars + [v]),i) == runtime_getVal(r,i)
  { assert (r.vars + [v])[i] == r.vars[i]; }

  lemma static_getType_dom(r: SEnv, i: nat, v: Ty)
    requires static_getType(r,i) == Some(v)
    ensures i < |r|
  {}
  lemma static_getType_not_dom(r: SEnv, i: nat)
    requires static_getType(r,i) == None
    ensures i >= |r|
  {}
  lemma static_getType_last(r: SEnv, v: Ty)
    ensures static_getType(r + [v],|r|) == Some(v)
  { assert (r + [v])[|r|] == v; }

  lemma find_class_dom(r: CT, i: nat, v: Class)
    requires find_class(r,i) == Some(v)
    ensures i < |r|
  {}

  lemma gget_Some<T>(xs: seq<T>, i: nat)
    requires i < |xs|
    ensures exists x :: gget(xs,i) == Some(x)
  { assert gget(xs,i) == Some(xs[i]); }
  lemma runtime_getObj_Some(h: Heap, i: Loc)
    requires i < |h|
    ensures exists t, vs :: runtime_getObj(h,i) == Some(Obj(t,vs))
  { assert runtime_getObj(h,i) == Some(Obj(h[i].rt,h[i].fields)); }
  lemma find_class_Some(ct: CT, c: ClassName)
    requires c < |ct|
    ensures exists d :: find_class(ct,c) == Some(d)
  { gget_Some(ct,c); }
  lemma nth_error_Some_exists<T>(xs: seq<T>, i: nat)
    requires i < |xs|
    ensures exists x :: gget(xs,i) == Some(x)
  { gget_Some(xs,i); }
  lemma Forall_nth_error<T>(p: T -> bool, xs: seq<T>, i: nat, x: T)
    requires Forall(p,xs) && gget(xs,i) == Some(x)
    ensures p(x)
  { assert x in xs; }
  lemma Forall_update<T>(p: T -> bool, xs: seq<T>, i: nat, v: T)
    requires Forall(p,xs) && p(v) && i < |xs|
    ensures Forall(p,update(i,v,xs))
  {
    forall x | x in update(i,v,xs) ensures p(x) {
      var j :| 0 <= j < |xs| && xs[i := v][j] == x;
      if i != j { assert xs[j] == x; assert x in xs; }
    }
  }
  lemma Forall2_nth_error<T,U>(p: (T,U) -> bool, xs: seq<T>, ys: seq<U>, i: nat, x: T, y: U)
    requires Forall2(p,xs,ys) && gget(xs,i) == Some(x) && gget(ys,i) == Some(y)
    ensures p(x,y)
  {}
  lemma Forall2_update<T,U>(p: (T,U) -> bool, xs: seq<T>, ys: seq<U>, i: nat, x: T)
    requires Forall2(p,xs,ys) && i < |ys|
    requires forall y :: gget(ys,i) == Some(y) ==> p(x,y)
    ensures Forall2(p,update(i,x,xs),ys)
  {
    assert p(x,ys[i]);
    forall j | 0 <= j < |xs| ensures p(update(i,x,xs)[j],ys[j]) {
      if j != i { assert p(xs[j],ys[j]); }
    }
  }
}
