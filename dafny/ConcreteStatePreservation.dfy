module ConcreteStatePreservation {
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

  lemma concrete_state_preservation(ct: CT, s: SEnv, r: REnv, h: Heap, st: Stmt,
                                    u: REnv, g: Heap, t: SEnv, root: Loc, c0: ClassName, vs0: Values,
                                    i: Loc, c: ClassName, q: QR, vs: Values, f: Var)
    requires runtime_getObj(h,root) == Some(Obj(RT(Imm_r,c0),vs0)) && reachable_abs(ct,h,root,i)
    requires wf_r_config(ct,s,r,h) && stmt_typing(ct,s,ConcreteState,st,t) && eval_stmt(ct,r,h,st,OK,u,g)
    requires runtime_getObj(h,i) == Some(Obj(RT(q,c),vs))
    ensures exists ws :: runtime_getObj(g,i) == Some(Obj(RT(q,c),ws)) && gget(vs,f) == gget(ws,f)
  {
    reachable_abs_from_imm_points_to_imm(ct,s,r,h,root,c0,vs0,i);
    shallow_abstract_immutability(ct,s,ConcreteState,r,h,st,u,g,t,i,c,vs,f);
  }
}
