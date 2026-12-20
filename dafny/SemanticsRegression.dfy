module SemanticsRegression {
  import opened Syntax
  import opened Helpers
  import opened Pico
  import opened Typing
  import opened Bigstep
  import opened Subtyping
  import opened ViewpointAdaptation

  lemma allocation_then_skip_executes(ct: CT, r: REnv, h: Heap, x: Var, b: QC, c: ClassName, zs: seq<Var>,
                                     l: Loc, q: QR, vs: Values, a: Obj, k: QR, u: REnv, g: Heap)
    requires runtime_getVal(r,0) == Some(Iot(l)) && runtime_lookup_list(r,zs) == Some(vs)
    requires r_muttype(h,l) == Some(q) && vpa_mutability_object_creation(q,b) == k
    requires a == Obj(RT(k,c),vs) && g == h+[a] && u == SetVars(r,update(x,Iot(|h|),r.vars))
    ensures eval_stmt(ct,r,h,SSeq(SNew(x,b,c,zs),SSkip),OK,u,g)
  {
    var o := Out(OK,u,g);
    assert Run(ct,r,h,SNew(x,b,c,zs),Leaf,o);
    assert Run(ct,u,g,SSkip,Leaf,o);
    assert Run(ct,r,h,SSeq(SNew(x,b,c,zs),SSkip),Pair(Leaf,o,Leaf),o);
  }
  lemma field_write_npe_executes(ct: CT, r: REnv, h: Heap, x: Var, f: Var, y: Var)
    requires runtime_getVal(r,x) == Some(Null_a)
    ensures eval_stmt(ct,r,h,SFldWrite(x,f,y),NPE,r,h)
  { assert Run(ct,r,h,SFldWrite(x,f,y),Leaf,Out(NPE,r,h)); }
  lemma field_write_mutation_exception_executes(ct: CT, r: REnv, h: Heap, x: Var, f: Var, y: Var,
                                               l: Loc, o: Obj, a: A, before: Value, v: Value)
    requires runtime_getVal(r,x) == Some(Iot(l)) && runtime_getObj(h,l) == Some(o)
    requires getVal(o.fields,f) == Some(before) && sf_assignability_rel(ct,o.rt.c,f,a)
    requires runtime_getVal(r,y) == Some(v) && runtime_vpa_assignability(o.rt.q,a) == Final
    ensures eval_stmt(ct,r,h,SFldWrite(x,f,y),MUTATIONEXP,r,h)
  { assert Run(ct,r,h,SFldWrite(x,f,y),Leaf,Out(MUTATIONEXP,r,h)); }
  lemma sequence_propagates_npe(ct: CT, r: REnv, h: Heap, a: Stmt, b: Stmt, u: REnv, g: Heap)
    requires eval_stmt(ct,r,h,a,NPE,u,g)
    ensures eval_stmt(ct,r,h,SSeq(a,b),NPE,u,g)
  {
    var o := Out(NPE,u,g);
    var d :| Run(ct,r,h,a,d,o);
    assert Run(ct,r,h,SSeq(a,b),Pair(d,o,Leaf),o);
  }
  lemma sequence_propagates_mutation_exception(ct: CT, r: REnv, h: Heap, a: Stmt, b: Stmt, u: REnv, g: Heap)
    requires eval_stmt(ct,r,h,a,MUTATIONEXP,u,g)
    ensures eval_stmt(ct,r,h,SSeq(a,b),MUTATIONEXP,u,g)
  {
    var o := Out(MUTATIONEXP,u,g);
    var d :| Run(ct,r,h,a,d,o);
    assert Run(ct,r,h,SSeq(a,b),Pair(d,o,Leaf),o);
  }
}
