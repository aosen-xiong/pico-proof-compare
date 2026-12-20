module ConcreteState {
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

  lemma wf_config_variable_typable(ct: CT, s: SEnv, r: REnv, h: Heap, x: Var, l: Loc, t: Ty)
    requires wf_r_config(ct,s,r,h) && static_getType(s,x) == Some(t) && runtime_getVal(r,x) == Some(Iot(l))
    ensures exists k :: wf_r_typable(ct,h,l,t,k)
  {
    var k := h[r.vars[0].loc].rt.q;
    assert Typed(ct,h,r.vars[x],s[x],k);
    assert wf_r_typable(ct,h,l,t,k);
  }
  lemma concrete_assignability_field_write_requires_mutable_receiver(ct: CT, s: SEnv, mt: Scope, x: Var, f: Var, y: Var, t: SEnv)
    requires Strict(mt) && stmt_typing(ct,s,mt,SFldWrite(x,f,y),t)
    ensures exists a :: static_getType(s,x) == Some(a) && a.q == Mut
  {
    var fd,b := WritePremises(ct,s,mt,x,f,y,t);
    assert static_getType(s,x) == Some(s[x]) && s[x].q == Mut;
  }
  lemma transitive_state_field_write_requires_mutable_receiver(ct: CT, s: SEnv, x: Var, f: Var, y: Var, t: SEnv)
    requires stmt_typing(ct,s,TransitiveState,SFldWrite(x,f,y),t)
    ensures exists a :: static_getType(s,x) == Some(a) && a.q == Mut
  { concrete_assignability_field_write_requires_mutable_receiver(ct,s,TransitiveState,x,f,y,t); }
  lemma concrete_assignability_write_cannot_target_immutable(ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap, x: Var,
                                                           f: Var, y: Var, t: SEnv, l: Loc, c: ClassName, vs: Values)
    requires Strict(mt) && wf_r_config(ct,s,r,h) && stmt_typing(ct,s,mt,SFldWrite(x,f,y),t)
    requires runtime_getVal(r,x) == Some(Iot(l)) && runtime_getObj(h,l) == Some(Obj(RT(Imm_r,c),vs))
    ensures false
  {
    concrete_assignability_field_write_requires_mutable_receiver(ct,s,mt,x,f,y,t);
    var a :| static_getType(s,x) == Some(a) && a.q == Mut;
    wf_config_variable_typable(ct,s,r,h,x,l,a);
  }
  lemma concrete_state_write_cannot_target_immutable(ct: CT, s: SEnv, r: REnv, h: Heap, x: Var,
                                                     f: Var, y: Var, t: SEnv, l: Loc, c: ClassName, vs: Values)
    requires wf_r_config(ct,s,r,h) && stmt_typing(ct,s,ConcreteState,SFldWrite(x,f,y),t)
    requires runtime_getVal(r,x) == Some(Iot(l)) && runtime_getObj(h,l) == Some(Obj(RT(Imm_r,c),vs))
    ensures false
  { concrete_assignability_write_cannot_target_immutable(ct,s,ConcreteState,r,h,x,f,y,t,l,c,vs); }
  lemma transitive_state_write_cannot_target_immutable(ct: CT, s: SEnv, r: REnv, h: Heap, x: Var,
                                                     f: Var, y: Var, t: SEnv, l: Loc, c: ClassName, vs: Values)
    requires wf_r_config(ct,s,r,h) && stmt_typing(ct,s,TransitiveState,SFldWrite(x,f,y),t)
    requires runtime_getVal(r,x) == Some(Iot(l)) && runtime_getObj(h,l) == Some(Obj(RT(Imm_r,c),vs))
    ensures false
  { concrete_assignability_write_cannot_target_immutable(ct,s,TransitiveState,r,h,x,f,y,t,l,c,vs); }
}
