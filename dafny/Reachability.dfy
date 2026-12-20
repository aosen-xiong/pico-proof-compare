module Reachability {
  import opened Syntax
  import opened Helpers
  import opened Typing

  predicate heap_edge(h: Heap, x: Loc, y: Loc) {
    x < |h| && y < |h| && Iot(y) in h[x].fields
  }
  ghost predicate edge_path(h: Heap, x: Loc, y: Loc, p: seq<Loc>) decreases |p| {
    if p == [] then x == y else heap_edge(h,x,p[0]) && edge_path(h,p[0],y,p[1..])
  }
  ghost predicate reachable(h: Heap, x: Loc, y: Loc) {
    x < |h| && exists p :: edge_path(h,x,y,p)
  }
  lemma heap_edge_reachable(h: Heap, x: Loc, y: Loc)
    requires heap_edge(h,x,y)
    ensures reachable(h,x,y)
  { assert edge_path(h,x,y,[y]); }
  lemma heap_edge_target_dom(h: Heap, x: Loc, y: Loc)
    requires heap_edge(h,x,y)
    ensures y < |h|
  {}
  lemma reachable_source_dom(h: Heap, x: Loc, y: Loc)
    requires reachable(h,x,y)
    ensures x < |h|
  {}
  lemma edge_path_app(h: Heap, x: Loc, y: Loc, z: Loc, p: seq<Loc>, q: seq<Loc>)
    requires edge_path(h,x,y,p) && edge_path(h,y,z,q)
    ensures edge_path(h,x,z,p+q)
    decreases |p|
  {
    if p == [] { assert p+q == q; }
    if p != [] {
      edge_path_app(h,p[0],y,z,p[1..],q);
      assert (p+q)[1..] == p[1..]+q;
    }
  }
  lemma edge_path_tail(h: Heap, x: Loc, y: Loc, z: Loc, p: seq<Loc>)
    requires edge_path(h,x,y,[z]+p)
    ensures edge_path(h,z,y,p)
  { assert ([z]+p)[1..] == p; }
  lemma reachable_edge_path(h: Heap, x: Loc, y: Loc)
    requires reachable(h,x,y)
    ensures exists p :: edge_path(h,x,y,p)
  {}
  lemma edge_path_suffix(h: Heap, x: Loc, y: Loc, p: seq<Loc>, pre: seq<Loc>, m: Loc, s: seq<Loc>)
    requires edge_path(h,x,y,p) && [x]+p == pre+[m]+s
    ensures edge_path(h,m,y,s)
    decreases |pre|
  {
    if pre == [] {
      assert ([x]+p)[0] == ([m]+s)[0];
      assert ([x]+p)[1..] == p == ([m]+s)[1..] == s;
    } else {
      assert ([x]+p)[1..] == p == (pre+[m]+s)[1..] == pre[1..]+[m]+s;
      assert p == [p[0]]+p[1..];
      edge_path_suffix(h,p[0],y,p[1..],pre[1..],m,s);
    }
  }
  ghost predicate Unique(p: seq<Loc>) {
    forall i,j :: 0 <= i < j < |p| ==> p[i] != p[j]
  }
  lemma edge_path_simplify(h: Heap, x: Loc, y: Loc, p: seq<Loc>) returns (q: seq<Loc>)
    requires edge_path(h,x,y,p)
    ensures edge_path(h,x,y,q) && Unique([x]+q)
    decreases |p|
  {
    if p == [] { q := []; }
    else {
      var r := edge_path_simplify(h,p[0],y,p[1..]);
      var t := [p[0]]+r;
      if x in t {
        var i :| 0 <= i < |t| && t[i] == x;
        q := t[i+1..];
        assert t == t[..i]+[x]+q;
        edge_path_suffix(h,p[0],y,r,t[..i],x,q);
        assert [x]+q == t[i..];
        forall a,b | 0 <= a < b < |[x]+q|
          ensures ([x]+q)[a] != ([x]+q)[b]
        { assert t[i+a] != t[i+b]; }
      } else {
        q := t;
        assert t[1..] == r;
        forall a,b | 0 <= a < b < |[x]+q|
          ensures ([x]+q)[a] != ([x]+q)[b]
        { if a > 0 { assert t[a-1] != t[b-1]; } else { assert t[b-1] in t; } }
      }
    }
  }
  lemma edge_path_nodes_dom(h: Heap, x: Loc, y: Loc, p: seq<Loc>)
    requires edge_path(h,x,y,p) && x < |h|
    ensures forall v :: v in [x]+p ==> v < |h|
    decreases |p|
  {
    if p != [] {
      edge_path_nodes_dom(h,p[0],y,p[1..]);
      assert [p[0]]+p[1..] == p;
    }
  }
  lemma Bound(p: seq<Loc>, s: set<Loc>)
    requires Unique(p) && (forall v :: v in p ==> v in s)
    ensures |p| <= |s|
  {
    if p != [] {
      forall i,j | 0 <= i < j < |p[1..]|
        ensures p[1..][i] != p[1..][j]
      { assert p[i+1] != p[j+1]; }
      forall v | v in p[1..] ensures v in s-{p[0]}
      { var i :| 0 <= i < |p[1..]| && p[1..][i] == v; assert p[0] != p[i+1]; }
      assert p[0] in s;
      Bound(p[1..],s-{p[0]});
    }
  }
  ghost function Domain(n: nat): set<Loc> {
    if n == 0 then {} else Domain(n-1)+{n-1}
  }
  lemma DomainSize(n: nat)
    ensures |Domain(n)| == n
    ensures forall v: Loc :: v in Domain(n) <==> v < n
  { if n > 0 { DomainSize(n-1); assert n-1 !in Domain(n-1); } }
  lemma simple_edge_path_length(h: Heap, x: Loc, y: Loc, p: seq<Loc>)
    requires edge_path(h,x,y,p) && Unique([x]+p) && x < |h|
    ensures |p| < |h|
  {
    edge_path_nodes_dom(h,x,y,p);
    DomainSize(|h|);
    Bound([x]+p,Domain(|h|));
  }

  predicate reachable_in(h: Heap, fuel: nat, x: Loc, y: Loc)
    decreases fuel
  {
    x == y || (fuel > 0 && exists z: nat :: z < |h| && heap_edge(h,x,z) && reachable_in(h,fuel-1,z,y))
  }
  lemma edge_path_reachable_in(h: Heap, x: Loc, y: Loc, p: seq<Loc>, fuel: nat)
    requires edge_path(h,x,y,p) && |p| <= fuel
    ensures reachable_in(h,fuel,x,y)
    decreases |p|
  {
    if p != [] {
      edge_path_reachable_in(h,p[0],y,p[1..],fuel-1);
      assert heap_edge(h,x,p[0]);
    }
  }
  lemma reachable_in_reachable(h: Heap, fuel: nat, x: Loc, y: Loc)
    requires x < |h| && reachable_in(h,fuel,x,y)
    ensures reachable(h,x,y)
    decreases fuel
  {
    if x == y { assert edge_path(h,x,y,[]); }
    else {
      var z: nat :| z < |h| && heap_edge(h,x,z) && reachable_in(h,fuel-1,z,y);
      reachable_in_reachable(h,fuel-1,z,y);
      var p :| edge_path(h,z,y,p);
      assert ([z]+p)[1..] == p;
      assert edge_path(h,x,y,[z]+p);
    }
  }
  predicate Any<T>(xs: seq<T>, test: T -> bool) {
    exists i :: 0 <= i < |xs| && test(xs[i])
  }
  lemma exists_in_list_dec<T>(xs: seq<T>, test: T -> bool, p: T -> bool)
    requires forall x :: test(x) == p(x)
    ensures Any(xs,test) <==> exists x :: x in xs && p(x)
  {
    if Any(xs,test) {
      var i :| 0 <= i < |xs| && test(xs[i]);
      assert xs[i] in xs;
    } else if exists x :: x in xs && p(x) {
      var x :| x in xs && p(x);
      var i :| 0 <= i < |xs| && xs[i] == x;
      assert test(xs[i]);
    }
  }
  predicate Equal(v: Value, w: Value) { v == w }
  lemma value_eq_dec(v: Value, w: Value)
    ensures Equal(v,w) <==> v == w
  {}
  lemma heap_edge_dec(h: Heap, x: Loc, y: Loc)
    ensures heap_edge(h,x,y) <==> (exists o: Obj, f: nat ::
      runtime_getObj(h,x) == Some(o) && getVal(o.fields,f) == Some(Iot(y)) && y < |h|)
  {
    if heap_edge(h,x,y) {
      var f :| 0 <= f < |h[x].fields| && h[x].fields[f] == Iot(y);
      assert runtime_getObj(h,x) == Some(h[x]);
      assert getVal(h[x].fields,f) == Some(Iot(y));
    }
  }
  predicate Search(h: Heap, x: Loc, y: Loc) {
    x < |h| && reachable_in(h,|h|,x,y)
  }
  lemma reachable_dec(h: Heap, x: Loc, y: Loc)
    ensures Search(h,x,y) <==> reachable(h,x,y)
  {
    if Search(h,x,y) { reachable_in_reachable(h,|h|,x,y); }
    if reachable(h,x,y) {
      var p :| edge_path(h,x,y,p);
      var q := edge_path_simplify(h,x,y,p);
      simple_edge_path_length(h,x,y,q);
      edge_path_reachable_in(h,x,y,q,|h|);
    }
  }
  ghost predicate AbsEdge(ct: CT, h: Heap, x: Loc, y: Loc) {
    x < |h| && y < |h| && exists k: nat ::
      getVal(h[x].fields,k) == Some(Iot(y)) &&
      (sf_mutability_rel(ct,h[x].rt.c,k,RDM_f) || sf_mutability_rel(ct,h[x].rt.c,k,Imm_f)) &&
      (sf_assignability_rel(ct,h[x].rt.c,k,RDA) || sf_assignability_rel(ct,h[x].rt.c,k,Final))
  }
  ghost predicate AbsPath(ct: CT, h: Heap, x: Loc, y: Loc, p: seq<Loc>)
    decreases |p|
  {
    if p == [] then x == y else AbsEdge(ct,h,x,p[0]) && AbsPath(ct,h,p[0],y,p[1..])
  }
  ghost predicate reachable_abs(ct: CT, h: Heap, x: Loc, y: Loc) {
    x < |h| && exists p :: AbsPath(ct,h,x,y,p)
  }
  ghost function protected_locset(ct: CT, h: Heap, x: Loc): Loc -> bool {
    (y: Loc) => reachable_abs(ct,h,x,y)
  }
}
