module ReadonlyNoMutation {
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
  import opened ReadonlyHelper
  import opened ReadonlyStatePreservation

  lemma readonly_state_statement_preservation(ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap, st: Stmt,
                                               u: REnv, g: Heap, t: SEnv, i: Loc, c: ClassName, q: QR,
                                               vs: Values, ws: Values, f: Var)
    requires Respects(h,s,r) && wf_r_config(ct,s,r,h) && stmt_typing(ct,s,mt,st,t) && Readonly(mt)
    requires eval_stmt(ct,r,h,st,OK,u,g) && reachable_locations_from_initial_env(h,r,i)
    requires runtime_getObj(h,i) == Some(Obj(RT(q,c),vs)) && runtime_getObj(g,i) == Some(Obj(RT(q,c),ws))
    requires sf_assignability_rel(ct,c,f,Final) || sf_assignability_rel(ct,c,f,RDA)
    ensures gget(vs,f) == gget(ws,f)
  { RootSlot(ct,s,mt,r,h,st,u,g,t,i,f); }
}
