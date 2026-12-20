module AbstractStatePreservation {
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

  ghost predicate Protected(ct: CT, c: ClassName, f: Var, mt: Scope) {
    sf_assignability_rel(ct,c,f,Final) || sf_assignability_rel(ct,c,f,RDA) || Strict(mt)
  }
  ghost predicate Unchanged(h: Heap, g: Heap, i: Loc, f: Var) {
    i < |h| && i < |g| && h[i].rt == g[i].rt && gget(h[i].fields,f) == gget(g[i].fields,f)
  }
  lemma imm_step_preserves_imm(ct: CT, s: SEnv, r: REnv, h: Heap, x: Loc, c: ClassName, vs: Values, y: Loc, f: Var)
    requires wf_r_config(ct,s,r,h) && runtime_getObj(h,x) == Some(Obj(RT(Imm_r,c),vs))
    requires y < |h| && gget(vs,f) == Some(Iot(y))
    requires sf_mutability_rel(ct,c,f,RDM_f) || sf_mutability_rel(ct,c,f,Imm_f)
    ensures exists d, ws :: runtime_getObj(h,y) == Some(Obj(RT(Imm_r,d),ws))
  {
    var fs := ObjectFields(ct,h,x);
    var fd :| FieldLookup(ct,c,f,fd) && (fd.ft.q == RDM_f || fd.ft.q == Imm_f);
    var gs :| CollectFields(ct,c,gs) && gget(gs,f) == Some(fd);
    collect_fields_deterministic_rel(ct,c,fs,gs);
    assert FieldOK(ct,h,Imm_r,vs[f],fs[f]);
    assert h[y] == Obj(RT(Imm_r,h[y].rt.c),h[y].fields);
  }
  lemma ImmPath(ct: CT, s: SEnv, r: REnv, h: Heap, x: Loc, y: Loc, p: seq<Loc>)
    requires wf_r_config(ct,s,r,h) && x < |h| && h[x].rt.q == Imm_r && AbsPath(ct,h,x,y,p)
    ensures y < |h| && h[y].rt.q == Imm_r
    decreases |p|
  {
    if p != [] {
      var c := h[x].rt.c;
      var f: nat :| getVal(h[x].fields,f) == Some(Iot(p[0])) &&
        (sf_mutability_rel(ct,c,f,RDM_f) || sf_mutability_rel(ct,c,f,Imm_f)) &&
        (sf_assignability_rel(ct,c,f,RDA) || sf_assignability_rel(ct,c,f,Final));
      imm_step_preserves_imm(ct,s,r,h,x,c,h[x].fields,p[0],f);
      ImmPath(ct,s,r,h,p[0],y,p[1..]);
    }
  }
  lemma reachable_abs_from_imm_points_to_imm(ct: CT, s: SEnv, r: REnv, h: Heap, x: Loc, c: ClassName, vs: Values, y: Loc)
    requires wf_r_config(ct,s,r,h) && runtime_getObj(h,x) == Some(Obj(RT(Imm_r,c),vs))
    requires reachable_abs(ct,h,x,y)
    ensures exists d, ws :: runtime_getObj(h,y) == Some(Obj(RT(Imm_r,d),ws))
  {
    var p :| AbsPath(ct,h,x,y,p);
    ImmPath(ct,s,r,h,x,y,p);
    assert h[y] == Obj(RT(Imm_r,h[y].rt.c),h[y].fields);
  }
  lemma protected_locset_all_imm(ct: CT, s: SEnv, r: REnv, h: Heap, x: Loc, c: ClassName, vs: Values, y: Loc)
    requires wf_r_config(ct,s,r,h) && runtime_getObj(h,x) == Some(Obj(RT(Imm_r,c),vs))
    requires protected_locset(ct,h,x)(y)
    ensures exists d, ws :: runtime_getObj(h,y) == Some(Obj(RT(Imm_r,d),ws))
  { reachable_abs_from_imm_points_to_imm(ct,s,r,h,x,c,vs,y); }

  lemma WriteSlot(ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap, x: Var, j: Var, y: Var, t: SEnv, o: Outcome, i: Loc, f: Var)
    requires wf_r_config(ct,s,r,h) && stmt_typing(ct,s,mt,SFldWrite(x,j,y),t)
    requires Write(ct,r,h,x,j,y,o) && o.tag == OK
    requires i < |h| && Protected(ct,h[i].rt.c,f,mt)
    requires h[i].rt.q == Imm_r || (x < |s| && x < |r.vars| && r.vars[x] == Iot(i) ==> s[x].q != Mut)
    ensures Unchanged(h,o.heap,i,f)
  {
    var fd,a := WritePremises(ct,s,mt,x,j,y,t);
    var l := r.vars[x].loc;
    var b :| sf_assignability_rel(ct,h[l].rt.c,j,b) &&
      o == (if runtime_vpa_assignability(h[l].rt.q,b) == Assignable
            then Out(OK,r,update_field(h,l,j,r.vars[y])) else Out(MUTATIONEXP,r,h));
    if l == i && j == f {
      assert Typed(ct,h,r.vars[x],s[x],h[r.vars[0].loc].rt.q);
      sf_assignability_consistent_subtype(ct,h[i].rt.c,s[x].c,f,b,a);
      assert s[x].q != Mut;
      if sf_assignability_rel(ct,h[i].rt.c,f,Final) {
        sf_assignability_deterministic_rel(ct,h[i].rt.c,f,b,Final);
      } else if sf_assignability_rel(ct,h[i].rt.c,f,RDA) {
        sf_assignability_deterministic_rel(ct,h[i].rt.c,f,b,RDA);
      }
      assert false;
    } else if l == i { nth_error_update_neq(h[i].fields,j,f,r.vars[y]); }
  }
  lemma ScopeAtCall(ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap, x: Var, m: MethodName, y: Var,
                          zs: seq<Var>, t: SEnv, vs: Values, l: Loc, c: ClassName, a: Method)
    requires wf_r_config(ct,s,r,h) && stmt_typing(ct,s,mt,SCall(x,m,y,zs),t)
    requires runtime_getVal(r,y) == Some(Iot(l)) && r_basetype(h,l) == Some(c)
    requires FindMethodWithName(ct,c,m,a) && runtime_lookup_list(r,zs) == Some(vs)
    ensures ScopeSub(a.sig.scope,mt)
  {
    var ts,p := CallPremises(ct,s,mt,x,m,y,zs,t);
    runtime_call_scope_eq(ct,s,r,h,y,s[y],l,c,m,a,p);
  }
  lemma ImmSlot(ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap, st: Stmt, t: SEnv, d: Tree, o: Outcome, i: Loc, f: Var)
    requires wf_r_config(ct,s,r,h) && stmt_typing(ct,s,mt,st,t) && Run(ct,r,h,st,d,o) && o.tag == OK
    requires i < |h| && h[i].rt.q == Imm_r && Protected(ct,h[i].rt.c,f,mt)
    ensures Unchanged(h,o.heap,i,f)
    decreases d
  {
    match st
    case SFldWrite(x,j,y) => WriteSlot(ct,s,mt,r,h,x,j,y,t,o,i,f);
    case SCall(x,m,y,zs) =>
      var l := r.vars[y].loc;
      var c := h[l].rt.c;
      var vs := runtime_lookup_list(r,zs).item;
      var a := d.md;
      var dc,out := typed_call_target(ct,s,mt,r,h,x,m,y,zs,t,vs,l,c,a);
      ScopeAtCall(ct,s,mt,r,h,x,m,y,zs,t,vs,l,c,a);
      ImmSlot(ct,Params(a.sig),a.sig.scope,Frame(l,vs),h,a.body.code,out,d.body,d.endState,i,f);
    case SSeq(a,b) =>
      var mid :| stmt_typing(ct,s,mt,a,mid) && stmt_typing(ct,mid,mt,b,t);
      ImmSlot(ct,s,mt,r,h,a,mid,d.left,d.mid,i,f);
      Sound(ct,s,mt,r,h,a,mid,d.left,d.mid);
      ImmSlot(ct,mid,mt,d.mid.env,d.mid.heap,b,t,d.right,o,i,f);
    case _ =>
  }

  lemma shallow_abstract_immutability(ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap, st: Stmt,
                                     u: REnv, g: Heap, t: SEnv, i: Loc, c: ClassName, vs: Values, f: Var)
    requires runtime_getObj(h,i) == Some(Obj(RT(Imm_r,c),vs)) && wf_r_config(ct,s,r,h)
    requires stmt_typing(ct,s,mt,st,t) && eval_stmt(ct,r,h,st,OK,u,g) && Protected(ct,c,f,mt)
    ensures exists ws :: runtime_getObj(g,i) == Some(Obj(RT(Imm_r,c),ws)) && gget(vs,f) == gget(ws,f)
  {
    var d :| Run(ct,r,h,st,d,Out(OK,u,g));
    ImmSlot(ct,s,mt,r,h,st,t,d,Out(OK,u,g),i,f);
    assert g[i] == Obj(RT(Imm_r,c),g[i].fields);
  }
  lemma abstract_state_preservation(ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap, st: Stmt,
                                    u: REnv, g: Heap, t: SEnv, root: Loc, c0: ClassName, vs0: Values,
                                    i: Loc, c: ClassName, q: QR, vs: Values, f: Var)
    requires runtime_getObj(h,root) == Some(Obj(RT(Imm_r,c0),vs0)) && reachable_abs(ct,h,root,i)
    requires wf_r_config(ct,s,r,h) && stmt_typing(ct,s,mt,st,t) && eval_stmt(ct,r,h,st,OK,u,g)
    requires runtime_getObj(h,i) == Some(Obj(RT(q,c),vs))
    requires sf_assignability_rel(ct,c,f,Final) || sf_assignability_rel(ct,c,f,RDA)
    ensures exists ws :: runtime_getObj(g,i) == Some(Obj(RT(q,c),ws)) && gget(vs,f) == gget(ws,f)
  {
    reachable_abs_from_imm_points_to_imm(ct,s,r,h,root,c0,vs0,i);
    shallow_abstract_immutability(ct,s,mt,r,h,st,u,g,t,i,c,vs,f);
  }

  lemma shallow_abstract_immutability_with_end(ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap, st: Stmt,
                                     u: REnv, g: Heap, t: SEnv, i: Loc, c: ClassName, vs: Values, ws: Values, f: Var)
    requires runtime_getObj(h,i) == Some(Obj(RT(Imm_r,c),vs)) && wf_r_config(ct,s,r,h)
    requires stmt_typing(ct,s,mt,st,t) && eval_stmt(ct,r,h,st,OK,u,g) && Protected(ct,c,f,mt)
    requires runtime_getObj(g,i) == Some(Obj(RT(Imm_r,c),ws))
    ensures gget(vs,f) == gget(ws,f)
  {
    var d :| Run(ct,r,h,st,d,Out(OK,u,g));
    ImmSlot(ct,s,mt,r,h,st,t,d,Out(OK,u,g),i,f);
    assert g[i] == Obj(RT(Imm_r,c),g[i].fields);
  }

  lemma abstract_state_preservation_with_end(ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap, st: Stmt,
                                    u: REnv, g: Heap, t: SEnv, root: Loc, c0: ClassName, vs0: Values,
                                    i: Loc, c: ClassName, q: QR, vs: Values, ws: Values, f: Var)
    requires runtime_getObj(h,root) == Some(Obj(RT(Imm_r,c0),vs0)) && reachable_abs(ct,h,root,i)
    requires wf_r_config(ct,s,r,h) && stmt_typing(ct,s,mt,st,t) && eval_stmt(ct,r,h,st,OK,u,g)
    requires runtime_getObj(h,i) == Some(Obj(RT(q,c),vs))
    requires sf_assignability_rel(ct,c,f,Final) || sf_assignability_rel(ct,c,f,RDA)
    requires runtime_getObj(g,i) == Some(Obj(RT(q,c),ws))
    ensures gget(vs,f) == gget(ws,f)
  {
    reachable_abs_from_imm_points_to_imm(ct,s,r,h,root,c0,vs0,i);
    shallow_abstract_immutability(ct,s,mt,r,h,st,u,g,t,i,c,vs,f);
  }
}
