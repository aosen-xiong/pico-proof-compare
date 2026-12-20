module Subtyping {
  import opened Syntax
  import opened Pico
  import opened Helpers

  predicate ScopeSub(child: Scope, parent: Scope) {
    child == parent || parent == AbstractState || child == TransitiveState
  }
  lemma concrete_assignability_submethod(child: Scope, parent: Scope)
    requires Strict(parent) && ScopeSub(child,parent)
    ensures Strict(child)
  {}
  lemma readonly_state_submethod(child: Scope, parent: Scope)
    requires Readonly(parent) && ScopeSub(child,parent)
    ensures Readonly(child)
  {}
  lemma lost_subtype_refl()
    ensures !Sub(Lost,Lost)
  { LostNotReflexive(); }
  lemma q_subtype_trans(x: Q, y: Q, z: Q)
    requires Sub(x,y) && Sub(y,z)
    ensures Sub(x,z)
  {}

  ghost function parent_lookup(ct: CT, c: ClassName): Opt<ClassName> {
    if c < |ct| then ct[c].sig.parent else None
  }

  // Each entry is the target of a single extends edge. The empty path is reflexivity.
  ghost predicate Path(ct: CT, c: ClassName, d: ClassName, path: seq<ClassName>)
    decreases |path|
  {
    c < |ct| && d < |ct| &&
      (if |path| == 0 then c == d
       else parent_lookup(ct,c) == Some(path[0]) && Path(ct,path[0],d,path[1..]))
  }
  ghost predicate Base(ct: CT, c: ClassName, d: ClassName) {
    exists path :: Path(ct,c,d,path)
  }
  lemma base_refl(ct: CT, c: ClassName)
    requires c < |ct|
    ensures Base(ct,c,c)
  { assert Path(ct,c,c,[]); }
  lemma base_extends(ct: CT, c: ClassName, d: ClassName)
    requires c < |ct| && d < |ct| && parent_lookup(ct,c) == Some(d)
    ensures Base(ct,c,d)
  { assert Path(ct,d,d,[]); assert Path(ct,c,d,[d]); }
  lemma Join(ct: CT, c: ClassName, d: ClassName, e: ClassName, xs: seq<nat>, ys: seq<nat>)
    requires Path(ct,c,d,xs) && Path(ct,d,e,ys)
    ensures Path(ct,c,e,xs+ys)
    decreases |xs|
  {
    if |xs| > 0 {
      Join(ct,xs[0],d,e,xs[1..],ys);
      assert (xs+ys)[1..] == xs[1..]+ys;
    } else { assert xs+ys == ys; }
  }
  lemma base_trans(ct: CT, c: ClassName, d: ClassName, e: ClassName)
    requires Base(ct,c,d) && Base(ct,d,e)
    ensures Base(ct,c,e)
  {
    var xs :| Path(ct,c,d,xs);
    var ys :| Path(ct,d,e,ys);
    Join(ct,c,d,e,xs,ys);
  }
  lemma base_subtype_domain(ct: CT, c: ClassName, d: ClassName)
    requires Base(ct,c,d)
    ensures c < |ct| && d < |ct|
  { var path :| Path(ct,c,d,path); }

  ghost predicate Qualified(ct: CT, x: Ty, y: Ty) {
    x.c < |ct| && y.c < |ct| && Sub(x.q,y.q) && Base(ct,x.c,y.c)
  }
  lemma qualified_type_subtype_base_subtype(ct: CT, x: Ty, y: Ty)
    requires Qualified(ct,x,y)
    ensures Base(ct,x.c,y.c)
  {}
  lemma qualified_type_subtype_q_subtype(ct: CT, x: Ty, y: Ty)
    requires Qualified(ct,x,y)
    ensures Sub(x.q,y.q)
  {}
  lemma qtype_refl(ct: CT, t: Ty)
    requires t.c < |ct| && t.q != Lost
    ensures Qualified(ct,t,t)
  { base_refl(ct,t.c); }
  lemma qtype_trans(ct: CT, x: Ty, y: Ty, z: Ty)
    requires Qualified(ct,x,y) && Qualified(ct,y,z)
    ensures Qualified(ct,x,z)
  {
    q_subtype_trans(x.q,y.q,z.q);
    base_trans(ct,x.c,y.c,z.c);
  }
}
