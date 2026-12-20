module TransitiveStatePreservation {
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
  import opened AbstractStatePreservation
  import opened ReadonlyStatePreservation
  import opened ReadonlyHelper

  lemma transitive_state_preservation(ct: CT, s: SEnv, r: REnv, h: Heap, st: Stmt, u: REnv, g: Heap,
                                    t: SEnv, x: Var, y: Var, m: MethodName, ty: Ty, md: Method, zs: seq<Var>,
                                    vs: Values, l: Loc, i: Loc, c: ClassName, q: QR, fields: Values, f: Var)
    requires st == SCall(x,m,y,zs) && static_getType(s,y) == Some(ty) && FindMethodWithName(ct,ty.c,m,md)
    requires wf_r_config(ct,s,r,h) && stmt_typing(ct,s,TransitiveState,st,t)
    requires eval_stmt(ct,r,h,st,OK,u,g) && runtime_getVal(r,y) == Some(Iot(l)) && runtime_lookup_list(r,zs) == Some(vs)
    requires reachable_locations_from_vals(h,[Iot(l)]+vs,i) && runtime_getObj(h,i) == Some(Obj(RT(q,c),fields))
    ensures exists ws :: runtime_getObj(g,i) == Some(Obj(RT(q,c),ws)) && gget(fields,f) == gget(ws,f)
  {
    CallSlot(ct,s,TransitiveState,r,h,x,m,y,zs,t,u,g,i,f);
    assert g[i] == Obj(RT(q,c),g[i].fields);
  }

  lemma transitive_state_preservation_with_end(ct: CT, s: SEnv, r: REnv, h: Heap, st: Stmt, u: REnv, g: Heap,
                                    t: SEnv, x: Var, y: Var, m: MethodName, ty: Ty, md: Method, zs: seq<Var>,
                                    vs: Values, l: Loc, i: Loc, c: ClassName, q: QR, fields: Values, ws: Values, f: Var)
    requires st == SCall(x,m,y,zs) && static_getType(s,y) == Some(ty) && FindMethodWithName(ct,ty.c,m,md)
    requires wf_r_config(ct,s,r,h) && stmt_typing(ct,s,TransitiveState,st,t)
    requires eval_stmt(ct,r,h,st,OK,u,g) && runtime_getVal(r,y) == Some(Iot(l)) && runtime_lookup_list(r,zs) == Some(vs)
    requires reachable_locations_from_vals(h,[Iot(l)]+vs,i) && runtime_getObj(h,i) == Some(Obj(RT(q,c),fields))
    requires runtime_getObj(g,i) == Some(Obj(RT(q,c),ws))
    ensures gget(fields,f) == gget(ws,f)
  {
    CallSlot(ct,s,TransitiveState,r,h,x,m,y,zs,t,u,g,i,f);
    assert g[i] == Obj(RT(q,c),g[i].fields);
  }
  lemma transitive_state_statement_preservation(ct: CT, s: SEnv, r: REnv, h: Heap, st: Stmt,
                                               u: REnv, g: Heap, t: SEnv, i: Loc, c: ClassName, q: QR,
                                               vs: Values, ws: Values, f: Var)
    requires Respects(h,s,r) && wf_r_config(ct,s,r,h) && stmt_typing(ct,s,TransitiveState,st,t)
    requires eval_stmt(ct,r,h,st,OK,u,g) && reachable_locations_from_initial_env(h,r,i)
    requires runtime_getObj(h,i) == Some(Obj(RT(q,c),vs)) && runtime_getObj(g,i) == Some(Obj(RT(q,c),ws))
    ensures gget(vs,f) == gget(ws,f)
  { RootSlot(ct,s,TransitiveState,r,h,st,u,g,t,i,f); }
}
