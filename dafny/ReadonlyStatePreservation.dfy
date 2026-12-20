module ReadonlyStatePreservation {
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
  import opened FrameColors
  import opened CallColors
  import opened ReadonlyHelper

  lemma After(p: Stack, ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap, st: Stmt, t: SEnv, d: Tree, o: Outcome)
    requires wf_r_config(ct,s,r,h) && stmt_typing(ct,s,mt,st,t) && Run(ct,r,h,st,d,o) && o.tag == OK
    requires Context(p,r,h)
    ensures Context(p,o.env,o.heap)
  {
    Receiver(ct,s,mt,r,h,st,t,d,o);
    RunExtends(ct,r,h,st,d,o);
    var l := r.vars[0].loc;
    assert get_this_var_mapping(r.vars) == Some(l);
    assert r_muttype(h,l) == r_muttype(o.heap,l);
    if r_muttype(h,l) == Some(Imm_r) { assert Root(p) == 0; }
  }
  lemma Assign(p: Stack, z: Paint, ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap,
               x: Var, e: Expr, t: SEnv, d: Tree, o: Outcome)
    requires wf_r_config(ct,s,r,h) && stmt_typing(ct,s,mt,SVarAss(x,e),t) && Run(ct,r,h,SVarAss(x,e),d,o) && o.tag == OK
    requires Readonly(mt) && Env(p,z,s,r) && Colored(p,z,ct,h)
    ensures Env(p,z,t,o.env)
  {
    var a :| expr_has_type(ct,s,mt,e,a) && Qualified(ct,a,s[x]);
    var v := Read(r,h,e).item.0;
    ReadColor(p,z,ct,s,mt,r,h,e,v,a);
    assert Sub(a.q,s[x].q);
    Updated(p,z,s,r,x,v);
  }
  lemma Preserve(p: Stack, z: Paint, ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap, st: Stmt, t: SEnv, d: Tree, o: Outcome, i: Loc, f: Var)
    returns (w: Paint)
    requires wf_r_config(ct,s,r,h) && stmt_typing(ct,s,mt,st,t) && Run(ct,r,h,st,d,o) && o.tag == OK
    requires Readonly(mt) && Env(p,z,s,r) && Colored(p,z,ct,h) && Context(p,r,h)
    requires i < |h| && z(i) != 1 && Protected(ct,h[i].rt.c,f,mt)
    ensures Retains(h,z,w) && Colored(p,w,ct,o.heap) && Env(p,w,t,o.env) && Unchanged(h,o.heap,i,f)
    decreases d
  {
    w := z;
    match st
    case SSkip =>
    case SLocal(a,x) =>
      forall j: nat | j < |t| ensures Mark(p,z,o.env.vars[j],t[j])
      { if j < |s| { assert Mark(p,z,r.vars[j],s[j]); } }
    case SVarAss(x,e) => Assign(p,z,ct,s,mt,r,h,x,e,t,d,o);
    case SFldWrite(x,j,y) =>
      assert Mark(p,z,r.vars[x],s[x]);
      WriteSlot(ct,s,mt,r,h,x,j,y,t,o,i,f);
      WriteColor(p,z,ct,s,mt,r,h,x,j,y,t,o);
    case SNew(x,b,c,zs) =>
      w := NewColor(p,z,ct,s,mt,r,h,x,b,c,zs,t,d,o);
      assert o.heap[i] == h[i];
    case SCall(x,m,y,zs) =>
      var l := r.vars[y].loc;
      var c := h[l].rt.c;
      var vs := runtime_lookup_list(r,zs).item;
      var a := d.md;
      var dc,out := typed_call_target(ct,s,mt,r,h,x,m,y,zs,t,vs,l,c,a);
      ScopeAtCall(ct,s,mt,r,h,x,m,y,zs,t,vs,l,c,a);
      Enter(p,z,ct,s,mt,r,h,x,m,y,zs,t,vs,l,c,a);
      Lift(p,z,ct,h,z(l));
      var n := Preserve([z(l)]+p,Raise(z),ct,Params(a.sig),a.sig.scope,Frame(l,vs),h,a.body.code,out,d.body,d.endState,i,f);
      Sound(ct,Params(a.sig),a.sig.scope,Frame(l,vs),h,a.body.code,out,d.body,d.endState);
      Exit(p,z,n,ct,s,mt,r,h,x,m,y,zs,t,vs,l,c,a,out,d.body,d.endState,o);
      w := Lower(z(l),n);
    case SSeq(a,b) =>
      var mid :| stmt_typing(ct,s,mt,a,mid) && stmt_typing(ct,mid,mt,b,t);
      var n := Preserve(p,z,ct,s,mt,r,h,a,mid,d.left,d.mid,i,f);
      Sound(ct,s,mt,r,h,a,mid,d.left,d.mid);
      After(p,ct,s,mt,r,h,a,mid,d.left,d.mid);
      RunExtends(ct,r,h,a,d.left,d.mid);
      assert n(i) == z(i);
      w := Preserve(p,n,ct,mid,mt,d.mid.env,d.mid.heap,b,t,d.right,o,i,f);
      forall j: nat | j < |h| ensures w(j) == z(j)
      { assert w(j) == n(j); }
  }

  ghost predicate reachable_locations_from_vals(h: Heap, vs: Values, i: Loc) {
    exists l: Loc :: Iot(l) in vs && reachable(h,l,i)
  }
  lemma reachable_locations_subset_reachable_from_method_frame(h: Heap, l: Loc, vs: Values)
    ensures forall i: Loc :: reachable_locations_from_vals(h,[Iot(l)]+vs,i) ==>
      reachable_locations_from_initial_env(h,Frame(l,vs),i)
  {}
  ghost function Initial(): Paint { (i: nat) => 0 }
  lemma InitialFrame(ct: CT, h: Heap, l: Loc, vs: Values, a: MethodSig)
    requires SafeRoots(a) && wf_r_config(ct,Params(a),Frame(l,vs),h)
    ensures Env([],Initial(),Params(a),Frame(l,vs)) && Colored([],Initial(),ct,h)
    ensures Context([],Frame(l,vs),h)
  {
    var r := Frame(l,vs);
    var s := Params(a);
    var z := Initial();
    Links([],0);
    forall i: nat | i < |s| ensures Mark([],z,r.vars[i],s[i])
    {
      if i > 0 {
        assert a.params[i-1] in a.params;
        assert Nonmutable(a.params[i-1].q);
      }
      assert Nonmutable(s[i].q);
      assert Tag([],s[i].q,0);
    }
    forall i: nat, f: nat, j: nat, fd: Field |
      i < |h| && FieldLookup(ct,h[i].rt.c,f,fd) && getVal(h[i].fields,f) == Some(Iot(j))
      ensures Edge([],z(i),z(j),fd.ft.q)
    { assert z(i) == 0 && z(j) == 0; }
  }
  lemma CallSlot(ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap, x: Var, m: MethodName, y: Var,
                 zs: seq<Var>, t: SEnv, u: REnv, g: Heap, i: Loc, f: Var)
    requires wf_r_config(ct,s,r,h) && stmt_typing(ct,s,mt,SCall(x,m,y,zs),t) && Readonly(mt)
    requires eval_stmt(ct,r,h,SCall(x,m,y,zs),OK,u,g) && i < |h| && Protected(ct,h[i].rt.c,f,mt)
    ensures Unchanged(h,g,i,f)
  {
    var d :| Run(ct,r,h,SCall(x,m,y,zs),d,Out(OK,u,g));
    var l := r.vars[y].loc;
    var c := h[l].rt.c;
    var vs := runtime_lookup_list(r,zs).item;
    var a := d.md;
    var dc,out := typed_call_target(ct,s,mt,r,h,x,m,y,zs,t,vs,l,c,a);
    ScopeAtCall(ct,s,mt,r,h,x,m,y,zs,t,vs,l,c,a);
    typed_safe_call_runtime_no_mutable_roots(ct,s,mt,r,h,x,m,y,zs,t,l,c,a);
    InitialFrame(ct,h,l,vs,a.sig);
    assert Initial()(i) == 0;
    var w := Preserve([],Initial(),ct,Params(a.sig),a.sig.scope,Frame(l,vs),h,a.body.code,out,d.body,d.endState,i,f);
  }
  lemma readonly_state_preservation(ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap, st: Stmt, u: REnv, g: Heap,
                                    t: SEnv, x: Var, y: Var, m: MethodName, ty: Ty, md: Method, zs: seq<Var>,
                                    vs: Values, l: Loc, i: Loc, c: ClassName, q: QR, fields: Values, f: Var)
    requires st == SCall(x,m,y,zs) && static_getType(s,y) == Some(ty) && FindMethodWithName(ct,ty.c,m,md)
    requires wf_r_config(ct,s,r,h) && stmt_typing(ct,s,mt,st,t) && Readonly(mt)
    requires eval_stmt(ct,r,h,st,OK,u,g) && runtime_getVal(r,y) == Some(Iot(l)) && runtime_lookup_list(r,zs) == Some(vs)
    requires reachable_locations_from_vals(h,[Iot(l)]+vs,i) && runtime_getObj(h,i) == Some(Obj(RT(q,c),fields))
    requires sf_assignability_rel(ct,c,f,Final) || sf_assignability_rel(ct,c,f,RDA)
    ensures exists ws :: runtime_getObj(g,i) == Some(Obj(RT(q,c),ws)) && gget(fields,f) == gget(ws,f)
  {
    CallSlot(ct,s,mt,r,h,x,m,y,zs,t,u,g,i,f);
    assert g[i] == Obj(RT(q,c),g[i].fields);
  }

  lemma readonly_field_write_preservation(ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap, st: Stmt,
                    u: REnv, g: Heap, t: SEnv, l: Loc, c: ClassName, vs: Values, f: Var,
                    ty: Ty, x: Var, j: Var, y: Var, q: QR)
    requires st == SFldWrite(x,j,y) && static_getType(s,x) == Some(ty) && ty.q == RO
    requires wf_r_config(ct,s,r,h) && stmt_typing(ct,s,mt,st,t) && Readonly(mt)
    requires eval_stmt(ct,r,h,st,OK,u,g) && runtime_getVal(r,x) == Some(Iot(l))
    requires runtime_getObj(h,l) == Some(Obj(RT(q,c),vs))
    requires sf_assignability_rel(ct,c,f,Final) || sf_assignability_rel(ct,c,f,RDA)
    ensures exists ws :: runtime_getObj(g,l) == Some(Obj(RT(q,c),ws)) && gget(vs,f) == gget(ws,f)
  {
    var d :| Run(ct,r,h,st,d,Out(OK,u,g));
    WriteSlot(ct,s,mt,r,h,x,j,y,t,Out(OK,u,g),l,f);
    assert g[l] == Obj(RT(q,c),g[l].fields);
  }
  lemma readonly_field_write_preservation_with_end(ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap, st: Stmt,
                    u: REnv, g: Heap, t: SEnv, l: Loc, c: ClassName, vs: Values, ws: Values, f: Var,
                    ty: Ty, x: Var, j: Var, y: Var, q: QR)
    requires st == SFldWrite(x,j,y) && static_getType(s,x) == Some(ty) && ty.q == RO
    requires wf_r_config(ct,s,r,h) && stmt_typing(ct,s,mt,st,t) && Readonly(mt)
    requires eval_stmt(ct,r,h,st,OK,u,g) && runtime_getVal(r,x) == Some(Iot(l))
    requires runtime_getObj(h,l) == Some(Obj(RT(q,c),vs)) && runtime_getObj(g,l) == Some(Obj(RT(q,c),ws))
    requires sf_assignability_rel(ct,c,f,Final) || sf_assignability_rel(ct,c,f,RDA)
    ensures gget(vs,f) == gget(ws,f)
  {
    var d :| Run(ct,r,h,st,d,Out(OK,u,g));
    WriteSlot(ct,s,mt,r,h,x,j,y,t,Out(OK,u,g),l,f);
    assert g[l] == Obj(RT(q,c),g[l].fields);
  }

  lemma readonly_state_preservation_with_end(ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap, st: Stmt, u: REnv, g: Heap,
                                    t: SEnv, x: Var, y: Var, m: MethodName, ty: Ty, md: Method, zs: seq<Var>,
                                    vs: Values, l: Loc, i: Loc, c: ClassName, q: QR, fields: Values, ws: Values, f: Var)
    requires st == SCall(x,m,y,zs) && static_getType(s,y) == Some(ty) && FindMethodWithName(ct,ty.c,m,md)
    requires wf_r_config(ct,s,r,h) && stmt_typing(ct,s,mt,st,t) && Readonly(mt)
    requires eval_stmt(ct,r,h,st,OK,u,g) && runtime_getVal(r,y) == Some(Iot(l)) && runtime_lookup_list(r,zs) == Some(vs)
    requires reachable_locations_from_vals(h,[Iot(l)]+vs,i) && runtime_getObj(h,i) == Some(Obj(RT(q,c),fields))
    requires sf_assignability_rel(ct,c,f,Final) || sf_assignability_rel(ct,c,f,RDA)
    requires runtime_getObj(g,i) == Some(Obj(RT(q,c),ws))
    ensures gget(fields,f) == gget(ws,f)
  {
    CallSlot(ct,s,mt,r,h,x,m,y,zs,t,u,g,i,f);
    assert g[i] == Obj(RT(q,c),g[i].fields);
  }

  lemma callee_frame_respects_protected_set(ct: CT, h: Heap, l: Loc, vs: Values, a: MethodSig)
    requires wf_r_config(ct,Params(a),Frame(l,vs),h) && SafeRoots(a)
    ensures Respects(h,Params(a),Frame(l,vs))
  {
    forall x: Var, t: Ty | static_getType(Params(a),x) == Some(t)
      ensures Nonmutable(t.q)
    { if x > 0 { assert t == a.params[x-1] && t in a.params; } }
    confinement_from_all_readonly_env(ct,Params(a),Frame(l,vs),h);
  }
  lemma successful_typed_safe_call_body(ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap, x: Var, m: MethodName, y: Var,
                                      zs: seq<Var>, t: SEnv, u: REnv, g: Heap, ty: Ty, md: Method, vs: Values, l: Loc)
    returns (a: Method, out: SEnv, v: REnv)
    requires static_getType(s,y) == Some(ty) && FindMethodWithName(ct,ty.c,m,md)
    requires wf_r_config(ct,s,r,h) && stmt_typing(ct,s,mt,SCall(x,m,y,zs),t)
    requires eval_stmt(ct,r,h,SCall(x,m,y,zs),OK,u,g) && runtime_getVal(r,y) == Some(Iot(l))
    requires runtime_lookup_list(r,zs) == Some(vs) && Readonly(mt)
    ensures Refines(ct,a.sig,md.sig) && stmt_typing(ct,Params(a.sig),a.sig.scope,a.body.code,out)
    ensures wf_r_config(ct,Params(a.sig),Frame(l,vs),h) && eval_stmt(ct,Frame(l,vs),h,a.body.code,OK,v,g)
    ensures SafeRoots(a.sig) && Readonly(a.sig.scope) && ScopeSub(a.sig.scope,mt)
  {
    var d :| Run(ct,r,h,SCall(x,m,y,zs),d,Out(OK,u,g));
    var c := h[l].rt.c;
    a := d.md;
    v := d.endState.env;
    var dc,ts := typed_call_target(ct,s,mt,r,h,x,m,y,zs,t,vs,l,c,a);
    out := ts;
    ScopeAtCall(ct,s,mt,r,h,x,m,y,zs,t,vs,l,c,a);
    typed_safe_call_runtime_no_mutable_roots(ct,s,mt,r,h,x,m,y,zs,t,l,c,a);
    runtime_call_signature_refines(ct,s,r,h,y,ty,l,c,m,a,md);
    assert Run(ct,Frame(l,vs),h,a.body.code,d.body,Out(OK,v,g));
  }
  lemma RootSlot(ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap, st: Stmt, u: REnv, g: Heap, t: SEnv, i: Loc, f: Var)
    requires Respects(h,s,r) && wf_r_config(ct,s,r,h) && stmt_typing(ct,s,mt,st,t) && Readonly(mt)
    requires eval_stmt(ct,r,h,st,OK,u,g) && i < |h| && Protected(ct,h[i].rt.c,f,mt)
    ensures Unchanged(h,g,i,f)
  {
    var z := Initial();
    Links([],0);
    forall j: nat, k: nat, l: nat, fd: Field |
      j < |h| && FieldLookup(ct,h[j].rt.c,k,fd) && getVal(h[j].fields,k) == Some(Iot(l))
      ensures Edge([],z(j),z(l),fd.ft.q)
    { assert z(j) == 0 && z(l) == 0; }
    assert Colored([],z,ct,h);
    forall x: nat | x < |s| ensures Mark([],z,r.vars[x],s[x])
    {
      if r.vars[x].Iot? {
        var l := r.vars[x].loc;
        assert Typed(ct,h,r.vars[x],s[x],h[r.vars[0].loc].rt.q);
        assert edge_path(h,l,l,[]) && reachable(h,l,l) && Iot(l) in r.vars;
        assert reachable_locations_from_initial_env(h,r,l);
        assert runtime_getVal(r,x) == Some(Iot(l)) && static_getType(s,x) == Some(s[x]);
        assert Nonmutable(s[x].q);
      }
    }
    var d :| Run(ct,r,h,st,d,Out(OK,u,g));
    var w := Preserve([],z,ct,s,mt,r,h,st,t,d,Out(OK,u,g),i,f);
  }
}
