module WFNOMutationEXP {
  import opened Syntax
  import opened Helpers
  import opened Pico
  import opened Typing
  import opened Bigstep
  import opened Subtyping
  import opened ViewpointAdaptation
  import opened Properties
  import opened Preservation

  lemma well_typed_field_write_no_mutation_exp(ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap,
                                             x: Var, f: Var, y: Var, t: SEnv)
    requires wf_r_config(ct,s,r,h) && stmt_typing(ct,s,mt,SFldWrite(x,f,y),t)
    requires eval_stmt(ct,r,h,SFldWrite(x,f,y),MUTATIONEXP,r,h)
    ensures false
  {
    var d :| Run(ct,r,h,SFldWrite(x,f,y),d,Out(MUTATIONEXP,r,h));
    WriteOK(ct,s,mt,r,h,x,f,y,t,Out(MUTATIONEXP,r,h));
  }
  lemma well_typed_no_mutation_exp(ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap, st: Stmt, u: REnv, g: Heap, t: SEnv)
    requires wf_r_config(ct,s,r,h) && stmt_typing(ct,s,mt,st,t) && eval_stmt(ct,r,h,st,MUTATIONEXP,u,g)
    ensures false
  {
    var d :| Run(ct,r,h,st,d,Out(MUTATIONEXP,u,g));
    Sound(ct,s,mt,r,h,st,t,d,Out(MUTATIONEXP,u,g));
  }
}
