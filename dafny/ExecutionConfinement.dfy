module ExecutionConfinement {
  import opened Syntax
  import opened Helpers
  import opened Pico
  import opened Typing
  import opened Bigstep
  import opened Subtyping
  import opened ViewpointAdaptation
  import opened Properties
  import opened Preservation
  import opened Reachability
  import opened FrameColors

  type Region = Loc -> bool
  ghost predicate Allowed(q: Region, n: Loc, i: Loc) { q(i) || i >= n }
  ghost predicate Valid(q: Region, n: Loc, v: Value) { v.Null_a? || Allowed(q,n,v.loc) }
  ghost predicate Clean(q: Region, n: Loc, vs: Values) {
    forall i: nat :: i < |vs| ==> Valid(q,n,vs[i])
  }
  ghost predicate Closed(q: Region, n: Loc, h: Heap) {
    forall i: Loc :: i < |h| && Allowed(q,n,i) ==> Clean(q,n,h[i].fields)
  }
  ghost predicate Confined(q: Region, n: Loc, r: REnv, h: Heap) {
    Clean(q,n,r.vars) && Closed(q,n,h)
  }
  ghost predicate raw_heap_edge(h: Heap, i: Loc, j: Loc) {
    i < |h| && exists f: nat :: getVal(h[i].fields,f) == Some(Iot(j))
  }
  ghost function Roots(h: Heap, r: REnv): Region {
    (i: Loc) => reachable_locations_from_initial_env(h,r,i)
  }
  lemma wf_config_value_dom(ct: CT, s: SEnv, r: REnv, h: Heap, x: Var, l: Loc)
    requires wf_r_config(ct,s,r,h) && runtime_getVal(r,x) == Some(Iot(l))
    ensures l < |h|
  { assert Typed(ct,h,r.vars[x],s[x],h[r.vars[0].loc].rt.q); }
  lemma wf_raw_edge_target_dom(ct: CT, h: Heap, i: Loc, j: Loc)
    requires wf_heap(ct,h) && raw_heap_edge(h,i,j)
    ensures j < |h|
  {
    var f: nat :| getVal(h[i].fields,f) == Some(Iot(j));
    OldEdge(ct,h,i,f,j);
  }
  lemma initial_state_is_confined(ct: CT, s: SEnv, r: REnv, h: Heap)
    requires wf_r_config(ct,s,r,h)
    ensures Confined(Roots(h,r),|h|,r,h)
  {
    var q := Roots(h,r);
    forall x: nat | x < |r.vars| ensures Valid(q,|h|,r.vars[x])
    {
      if r.vars[x].Iot? {
        var l := r.vars[x].loc;
        wf_config_value_dom(ct,s,r,h,x,l);
        assert edge_path(h,l,l,[]) && reachable(h,l,l);
        assert Iot(l) in r.vars;
        assert reachable_locations_from_initial_env(h,r,l);
      }
    }
    forall i: Loc | i < |h| && Allowed(q,|h|,i) ensures Clean(q,|h|,h[i].fields)
    {
      var l :| Iot(l) in r.vars && reachable(h,l,i);
      var p :| edge_path(h,l,i,p);
      forall f: nat | f < |h[i].fields| ensures Valid(q,|h|,h[i].fields[f])
      {
        if h[i].fields[f].Iot? {
          var j := h[i].fields[f].loc;
          OldEdge(ct,h,i,f,j);
          assert Iot(j) in h[i].fields;
          assert edge_path(h,i,j,[j]);
          edge_path_app(h,l,i,j,p,[j]);
          assert reachable(h,l,j);
          assert reachable_locations_from_initial_env(h,r,j);
        }
      }
    }
  }
  lemma eval_expr_preserves_confinement(ct: CT, r: REnv, h: Heap, e: Expr, l: Loc, q: Region, n: Loc)
    requires Confined(q,n,r,h) && eval_expr(ct,r,h,e,Iot(l),OK,r,h)
    ensures Allowed(q,n,l)
  {
    match e
    case ENull =>
    case EVar(x) => assert Valid(q,n,r.vars[x]);
    case EField(x,f) =>
      assert Valid(q,n,r.vars[x]);
      assert Clean(q,n,h[r.vars[x].loc].fields);
      assert Valid(q,n,h[r.vars[x].loc].fields[f]);
  }
  lemma raw_edge_after_update(h: Heap, l: Loc, a: Obj, f: Var, v: Value, i: Loc, j: Loc)
    requires runtime_getObj(h,l) == Some(a) && raw_heap_edge(update_field(h,l,f,v),i,j)
    ensures raw_heap_edge(h,i,j) || (i == l && v == Iot(j))
  {
    var g := update_field(h,l,f,v);
    var k: nat :| getVal(g[i].fields,k) == Some(Iot(j));
    if i != l || k != f { assert getVal(h[i].fields,k) == Some(Iot(j)); }
  }
  lemma raw_edge_after_append(h: Heap, a: Obj, i: Loc, j: Loc)
    requires raw_heap_edge(h+[a],i,j)
    ensures raw_heap_edge(h,i,j) || (i == |h| && exists f: nat :: getVal(a.fields,f) == Some(Iot(j)))
  { if i < |h| { assert (h+[a])[i] == h[i]; } }
  lemma env_confined_lookup_list(q: Region, n: Loc, r: REnv, zs: seq<Var>, vs: Values)
    requires Clean(q,n,r.vars) && runtime_lookup_list(r,zs) == Some(vs)
    ensures Clean(q,n,vs)
  {
    runtime_lookup_list_preserves_length(r,zs,vs);
    forall i: nat | i < |vs| ensures Valid(q,n,vs[i])
    {
      LookupAt((x: Var) => runtime_getVal(r,x),zs,vs,i);
      assert Valid(q,n,r.vars[zs[i]]);
    }
  }
  lemma CleanUpdate(q: Region, n: Loc, vs: Values, x: Var, v: Value)
    requires Clean(q,n,vs) && Valid(q,n,v)
    ensures Clean(q,n,update(x,v,vs))
  {
    forall i: nat | i < |vs| ensures Valid(q,n,update(x,v,vs)[i])
    { if i != x { assert Valid(q,n,vs[i]); } }
  }
  lemma env_confined_update(q: Region, n: Loc, r: REnv, x: Var, v: Value)
    requires Clean(q,n,r.vars) && Valid(q,n,v)
    ensures Clean(q,n,update_r_env_value(r,x,v).vars)
  { CleanUpdate(q,n,r.vars,x,v); }

  ghost predicate Fixed(q: Region, n: Loc, h: Heap, g: Heap) {
    n <= |g| && forall i: Loc :: i < n && i < |h| && !q(i) ==> g[i] == h[i]
  }
  lemma ConfinedWrite(q: Region, n: Loc, ct: CT, r: REnv, h: Heap, x: Var, f: Var, y: Var, o: Outcome)
    requires n <= |h| && Confined(q,n,r,h) && Write(ct,r,h,x,f,y,o)
    ensures Confined(q,n,o.env,o.heap) && Fixed(q,n,h,o.heap)
  {
    if o.tag == OK {
      var l := r.vars[x].loc;
      assert Valid(q,n,r.vars[x]) && Valid(q,n,r.vars[y]);
      assert Clean(q,n,h[l].fields);
      CleanUpdate(q,n,h[l].fields,f,r.vars[y]);
      var g := o.heap;
      assert g == update_field(h,l,f,r.vars[y]);
      forall i: Loc | i < |g| && Allowed(q,n,i) ensures Clean(q,n,g[i].fields)
      { if i != l { assert g[i] == h[i]; } }
      forall i: Loc | i < n && !q(i) ensures g[i] == h[i]
      { assert i != l; }
    }
  }
  lemma Trace(q: Region, n: Loc, ct: CT, r: REnv, h: Heap, st: Stmt, d: Tree, o: Outcome)
    requires n <= |h| && Confined(q,n,r,h) && Run(ct,r,h,st,d,o)
    ensures Confined(q,n,o.env,o.heap) && Fixed(q,n,h,o.heap)
    decreases d
  {
    match st
    case SSkip =>
    case SLocal(_,_) =>
      forall i: nat | i < |o.env.vars| ensures Valid(q,n,o.env.vars[i])
      { if i < |r.vars| { assert Valid(q,n,r.vars[i]); } }
    case SVarAss(x,e) =>
      if o.tag == OK {
        var v := Read(r,h,e).item.0;
        if v.Iot? { eval_expr_preserves_confinement(ct,r,h,e,v.loc,q,n); }
        env_confined_update(q,n,r,x,v);
      }
    case SFldWrite(x,f,y) => ConfinedWrite(q,n,ct,r,h,x,f,y,o);
    case SNew(x,b,c,zs) =>
      env_confined_lookup_list(q,n,r,zs,runtime_lookup_list(r,zs).item);
      env_confined_update(q,n,r,x,Iot(|h|));
      forall i: Loc | i < |o.heap| && Allowed(q,n,i) ensures Clean(q,n,o.heap[i].fields)
      { if i < |h| { assert o.heap[i] == h[i]; } }
    case SCall(x,m,y,zs) =>
      if r.vars[y].Iot? {
        var vs := runtime_lookup_list(r,zs).item;
        env_confined_lookup_list(q,n,r,zs,vs);
        var u := REnv([r.vars[y]]+vs);
        forall i: nat | i < |u.vars| ensures Valid(q,n,u.vars[i])
        { if i == 0 { assert Valid(q,n,r.vars[y]); } else { assert Valid(q,n,vs[i-1]); } }
        Trace(q,n,ct,u,h,d.md.body.code,d.body,d.endState);
        if o.tag == OK {
          var j := d.md.body.result;
          var v := d.endState.env.vars[j];
          assert Valid(q,n,v);
          env_confined_update(q,n,r,x,v);
        }
      }
    case SSeq(a,b) =>
      Trace(q,n,ct,r,h,a,d.left,d.mid);
      if d.mid.tag == OK {
        Trace(q,n,ct,d.mid.env,d.mid.heap,b,d.right,o);
        forall i: Loc | i < n && !q(i) ensures o.heap[i] == h[i]
        { assert d.mid.heap[i] == h[i]; }
      }
  }
  lemma eval_stmt_preserves_confinement(ct: CT, r: REnv, h: Heap, st: Stmt, a: Result, u: REnv, g: Heap, q: Region, n: Loc)
    requires n <= |h| && Confined(q,n,r,h) && eval_stmt(ct,r,h,st,a,u,g)
    ensures Confined(q,n,u,g)
  {
    var d :| Run(ct,r,h,st,d,Out(a,u,g));
    Trace(q,n,ct,r,h,st,d,Out(a,u,g));
  }
  lemma confined_eval_preserves_old_object(ct: CT, r: REnv, h: Heap, st: Stmt, u: REnv, g: Heap,
                                          q: Region, n: Loc, l: Loc, c: ClassName, k: QR, vs: Values, ws: Values)
    requires n <= |h| && Confined(q,n,r,h) && eval_stmt(ct,r,h,st,OK,u,g)
    requires runtime_getObj(h,l) == Some(Obj(RT(k,c),vs)) && runtime_getObj(g,l) == Some(Obj(RT(k,c),ws))
    requires l < n && !q(l)
    ensures vs == ws
  {
    var d :| Run(ct,r,h,st,d,Out(OK,u,g));
    Trace(q,n,ct,r,h,st,d,Out(OK,u,g));
    assert g[l] == h[l];
  }
  lemma eval_preserves_old_unreachable_object(ct: CT, s: SEnv, r: REnv, h: Heap, st: Stmt, u: REnv, g: Heap,
                                             l: Loc, c: ClassName, k: QR, vs: Values, ws: Values)
    requires wf_r_config(ct,s,r,h) && eval_stmt(ct,r,h,st,OK,u,g)
    requires runtime_getObj(h,l) == Some(Obj(RT(k,c),vs)) && runtime_getObj(g,l) == Some(Obj(RT(k,c),ws))
    requires !reachable_locations_from_initial_env(h,r,l)
    ensures vs == ws
  {
    initial_state_is_confined(ct,s,r,h);
    confined_eval_preserves_old_object(ct,r,h,st,u,g,Roots(h,r),|h|,l,c,k,vs,ws);
  }
}
