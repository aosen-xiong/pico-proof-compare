module ReadonlyHelper {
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

  ghost predicate Respects(h: Heap, s: SEnv, r: REnv) {
    forall x: Var, l: Loc, t: Ty :: (static_getType(s,x) == Some(t) &&
      runtime_getVal(r,x) == Some(Iot(l)) && reachable_locations_from_initial_env(h,r,l)) ==> Nonmutable(t.q)
  }
  lemma extract_receiver_from_wf_config(ct: CT, s: SEnv, r: REnv, h: Heap)
    requires wf_r_config(ct,s,r,h)
    ensures exists l, k :: get_this_var_mapping(r.vars) == Some(l) && l < |h| && r_muttype(h,l) == Some(k)
  {
    var l := r.vars[0].loc;
    assert get_this_var_mapping(r.vars) == Some(l) && r_muttype(h,l) == Some(h[l].rt.q);
  }
  lemma subtype_safe_implies_safe(ct: CT, a: Ty, b: Ty)
    requires Qualified(ct,a,b) && Nonmutable(a.q)
    ensures Nonmutable(b.q)
  {}
  lemma PathEnd(h: Heap, i: Loc, j: Loc, p: seq<Loc>)
    requires i < |h| && edge_path(h,i,j,p)
    ensures j < |h|
    decreases |p|
  { if p != [] { PathEnd(h,p[0],j,p[1..]); } }
  lemma reachable_dom(h: Heap, i: Loc, j: Loc)
    requires reachable(h,i,j)
    ensures j < |h|
  {
    var p :| edge_path(h,i,j,p);
    PathEnd(h,i,j,p);
  }
  lemma confinement_from_all_readonly_env(ct: CT, s: SEnv, r: REnv, h: Heap)
    requires wf_r_config(ct,s,r,h)
    requires forall y: Var, t: Ty :: static_getType(s,y) == Some(t) ==> Nonmutable(t.q)
    ensures Respects(h,s,r)
  {}
  lemma runtime_getObj_app_left_equal(h: Heap, a: Obj, i: Loc)
    requires i < |h|
    ensures runtime_getObj(h,i) == runtime_getObj(h+[a],i)
  {}
  lemma reachable_locations_from_initial_env_dom(h: Heap, r: REnv, i: Loc)
    requires reachable_locations_from_initial_env(h,r,i)
    ensures i < |h|
  {
    var l :| Iot(l) in r.vars && reachable(h,l,i);
    reachable_dom(h,l,i);
  }
}
