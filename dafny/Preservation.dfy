module Preservation {
  import opened Syntax
  import opened Helpers
  import opened Pico
  import opened Typing
  import opened Bigstep
  import opened Subtyping
  import opened ViewpointAdaptation
  import opened Properties

  lemma Arg(ct: CT, h: Heap, v: Value, a: Ty, p: Ty, t: Ty, k: QR, w: QR, mt: Scope)
    requires qualifier_typable_context(k,t.q,w) && Typed(ct,h,v,a,w) && Qualified(ct,a,CallView(mt,t,p))
    ensures Typed(ct,h,v,p,k)
  {
    if v.Iot? {
      base_trans(ct,h[v.loc].rt.c,a.c,p.c);
      assert Sub(a.q,CallView(mt,t,p).q);
      assert qualifier_typable_context(h[v.loc].rt.q,p.q,k);
    }
  }
  lemma StaticFrame(ct: CT, s: SEnv, r: REnv, h: Heap, y: Var, m: MethodName, zs: seq<Var>, vs: Values,
                    l: Loc, c: ClassName, md: Method, t: Ty, ts: SEnv, mt: Scope)
    requires wf_r_config(ct,s,r,h) && runtime_getVal(r,y) == Some(Iot(l)) && r_basetype(h,l) == Some(c)
    requires FindMethodWithName(ct,t.c,m,md) && static_getType(s,y) == Some(t)
    requires static_getType_list(s,zs) == Some(ts) && runtime_lookup_list(r,zs) == Some(vs)
    requires ReceiverOK(ct,mt,t,md.sig.recv)
    requires Forall2((a: Ty, p: Ty) => Qualified(ct,a,CallView(mt,t,p)),ts,md.sig.params)
    ensures wf_r_config(ct,Params(md.sig),Frame(l,vs),h)
  {
    var j := r.vars[0].loc;
    var w := h[j].rt.q;
    var k := h[l].rt.q;
    var ms := md.sig;
    assert Typed(ct,h,r.vars[y],s[y],w);
    base_subtype_domain(ct,c,t.c);
    method_body_well_typed_by_find(ct,t.c,m,md);
    var out :| stmt_typing(ct,Params(ms),ms.scope,md.body.code,out);
    stmt_typing_wf_env(ct,Params(ms),ms.scope,md.body.code,out);
    base_trans(ct,c,t.c,ms.recv.c);
    assert qualifier_typable_context(k,ms.recv.q,k);
    runtime_lookup_list_preserves_typing(ct,s,r,h,zs,vs,ts,j,w);
    forall i: nat | i < |vs| ensures Typed(ct,h,vs[i],ms.params[i],k)
    {
      assert Typed(ct,h,vs[i],ts[i],w);
      assert Qualified(ct,ts[i],CallView(mt,t,ms.params[i]));
      Arg(ct,h,vs[i],ts[i],ms.params[i],t,k,w,mt);
    }
    PackFrame(ct,h,l,vs,ms,k);
  }
  lemma callee_frame_wf_rs_ts(ct: CT, s: SEnv, r: REnv, h: Heap, y: Var, m: MethodName, zs: seq<Var>, vs: Values,
                           l: Loc, c: ClassName, md: Method, t: Ty, ts: SEnv, self: Ty)
    requires wf_r_config(ct,s,r,h) && runtime_getVal(r,y) == Some(Iot(l)) && r_basetype(h,l) == Some(c)
    requires FindMethodWithName(ct,t.c,m,md) && static_getType(s,y) == Some(t)
    requires static_getType_list(s,zs) == Some(ts) && runtime_lookup_list(r,zs) == Some(vs)
    requires get_this_qualified_type(s) == Some(self) && ReceiverOK(ct,ReadonlyState,t,md.sig.recv)
    requires Forall2((a: Ty, p: Ty) => Qualified(ct,a,CallView(ReadonlyState,t,p)),ts,md.sig.params)
    ensures wf_r_config(ct,Params(md.sig),Frame(l,vs),h)
  { StaticFrame(ct,s,r,h,y,m,zs,vs,l,c,md,t,ts,ReadonlyState); }
  lemma callee_frame_wf_abs(ct: CT, s: SEnv, r: REnv, h: Heap, y: Var, m: MethodName, zs: seq<Var>, vs: Values,
                           l: Loc, c: ClassName, md: Method, t: Ty, ts: SEnv, self: Ty)
    requires wf_r_config(ct,s,r,h) && runtime_getVal(r,y) == Some(Iot(l)) && r_basetype(h,l) == Some(c)
    requires FindMethodWithName(ct,t.c,m,md) && static_getType(s,y) == Some(t)
    requires static_getType_list(s,zs) == Some(ts) && runtime_lookup_list(r,zs) == Some(vs)
    requires get_this_qualified_type(s) == Some(self) && ReceiverOK(ct,AbstractState,t,md.sig.recv)
    requires Forall2((a: Ty, p: Ty) => Qualified(ct,a,CallView(AbstractState,t,p)),ts,md.sig.params)
    ensures wf_r_config(ct,Params(md.sig),Frame(l,vs),h)
  { StaticFrame(ct,s,r,h,y,m,zs,vs,l,c,md,t,ts,AbstractState); }
  lemma CallPremises(ct: CT, s: SEnv, mt: Scope, x: Var, m: MethodName, y: Var, zs: seq<Var>, t: SEnv)
    returns (ts: SEnv, md: Method)
    requires stmt_typing(ct,s,mt,SCall(x,m,y,zs),t)
    ensures 0 < x < |s| && y < |s| && t == s
    ensures static_getType_list(s,zs) == Some(ts) && FindMethodWithName(ct,s[y].c,m,md)
    ensures Qualified(ct,CallView(mt,s[y],md.sig.ret),s[x]) && ReceiverOK(ct,mt,s[y],md.sig.recv)
    ensures Forall2((a: Ty, p: Ty) => Qualified(ct,a,CallView(mt,s[y],p)),ts,md.sig.params)
    ensures CallScope(mt,md.sig.scope)
  {
    ts,md :| static_getType_list(s,zs) == Some(ts) && FindMethodWithName(ct,s[y].c,m,md) &&
      Qualified(ct,CallView(mt,s[y],md.sig.ret),s[x]) && ReceiverOK(ct,mt,s[y],md.sig.recv) &&
      Forall2((a: Ty, p: Ty) => Qualified(ct,a,CallView(mt,s[y],p)),ts,md.sig.params) &&
      CallScope(mt,md.sig.scope);
  }

  lemma typed_call_target(ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap, x: Var, m: MethodName, y: Var,
                          zs: seq<Var>, t: SEnv, vs: Values, l: Loc, c: ClassName, a: Method)
    returns (d: ClassName, out: SEnv)
    requires wf_r_config(ct,s,r,h) && stmt_typing(ct,s,mt,SCall(x,m,y,zs),t)
    requires runtime_getVal(r,y) == Some(Iot(l)) && r_basetype(h,l) == Some(c)
    requires FindMethodWithName(ct,c,m,a) && runtime_lookup_list(r,zs) == Some(vs)
    ensures d < |ct| && Base(ct,c,d) && find_class(ct,d) == Some(ct[d]) && a in ct[d].body.methods
    ensures wf_method(ct,d,a) && stmt_typing(ct,Params(a.sig),a.sig.scope,a.body.code,out)
    ensures wf_r_config(ct,Params(a.sig),Frame(l,vs),h)
    ensures a.body.result < |out| && Qualified(ct,out[a.body.result],a.sig.ret)
  {
    var ts,p := CallPremises(ct,s,mt,x,m,y,zs,t);
    StaticFrame(ct,s,r,h,y,m,zs,vs,l,c,p,s[y],ts,mt);
    runtime_call_signature_refines(ct,s,r,h,y,s[y],l,c,m,a,p);
    var n: nat :| Dispatch(ct,c,m,n) == Some(a);
    d := DeclaringClass(ct,c,m,a,n);
    refinement_preserves_callee_frame(ct,h,l,vs,c,a.sig,p.sig);
    out :| stmt_typing(ct,Params(a.sig),a.sig.scope,a.body.code,out) &&
      a.body.result < |out| && Qualified(ct,out[a.body.result],a.sig.ret);
  }
  lemma typed_call_has_wf_callee_frame(ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap, x: Var, m: MethodName, y: Var,
                          zs: seq<Var>, t: SEnv, vs: Values, l: Loc, c: ClassName, a: Method)
    requires wf_r_config(ct,s,r,h) && stmt_typing(ct,s,mt,SCall(x,m,y,zs),t)
    requires runtime_getVal(r,y) == Some(Iot(l)) && r_basetype(h,l) == Some(c)
    requires FindMethodWithName(ct,c,m,a) && runtime_lookup_list(r,zs) == Some(vs)
    ensures exists out :: (stmt_typing(ct,Params(a.sig),a.sig.scope,a.body.code,out) &&
      wf_r_config(ct,Params(a.sig),Frame(l,vs),h))
  { var d,out := typed_call_target(ct,s,mt,r,h,x,m,y,zs,t,vs,l,c,a); }
  lemma typed_safe_call_runtime_no_mutable_roots(ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap, x: Var, m: MethodName,
                                                y: Var, zs: seq<Var>, t: SEnv, l: Loc, c: ClassName, a: Method)
    requires wf_r_config(ct,s,r,h) && stmt_typing(ct,s,mt,SCall(x,m,y,zs),t) && Readonly(mt)
    requires runtime_getVal(r,y) == Some(Iot(l)) && r_basetype(h,l) == Some(c) && FindMethodWithName(ct,c,m,a)
    ensures SafeRoots(a.sig)
  {
    var ts,p := CallPremises(ct,s,mt,x,m,y,zs,t);
    runtime_call_scope_eq(ct,s,r,h,y,s[y],l,c,m,a,p);
    var n: nat :| Dispatch(ct,c,m,n) == Some(a);
    var d := DeclaringClass(ct,c,m,a,n);
    wf_method_readonly_roots(ct,d,a);
  }
  lemma FinishCall(ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap, x: Var, m: MethodName, y: Var,
                          zs: seq<Var>, t: SEnv, vs: Values, l: Loc, c: ClassName, a: Method, out: SEnv, body: Tree, b: Outcome, o: Outcome)
    requires wf_r_config(ct,s,r,h) && stmt_typing(ct,s,mt,SCall(x,m,y,zs),t)
    requires runtime_getVal(r,y) == Some(Iot(l)) && r_basetype(h,l) == Some(c)
    requires FindMethodWithName(ct,c,m,a) && runtime_lookup_list(r,zs) == Some(vs)
    requires Base(ct,c,a.sig.recv.c) && stmt_typing(ct,Params(a.sig),a.sig.scope,a.body.code,out)
    requires a.body.result < |out| && Qualified(ct,out[a.body.result],a.sig.ret)
    requires Run(ct,Frame(l,vs),h,a.body.code,body,b) && wf_r_config(ct,out,b.env,b.heap)
    requires Return(r,x,a,b,o) && o.tag == OK
    ensures wf_r_config(ct,t,o.env,o.heap)
  {
    var ts,p := CallPremises(ct,s,mt,x,m,y,zs,t);
    runtime_call_signature_refines(ct,s,r,h,y,s[y],l,c,m,a,p);
    var k := h[l].rt.q;
    var w := h[r.vars[0].loc].rt.q;
    var g := b.heap;
    var j := a.body.result;
    var v := b.env.vars[j];
    assert b.tag == OK;
    Receiver(ct,Params(a.sig),a.sig.scope,Frame(l,vs),h,a.body.code,out,body,b);
    RunExtends(ct,Frame(l,vs),h,a.body.code,body,b);
    assert b.env.vars[0] == Iot(l);
    assert g[l].rt == h[l].rt;
    assert Typed(ct,h,r.vars[y],s[y],w);
    assert wf_r_typable(ct,g,l,s[y],w);
    assert Typed(ct,g,b.env.vars[j],out[j],k);
    if v.Iot? {
      wf_r_typable_subtype(ct,g,v.loc,out[j],a.sig.ret,k);
      if Readonly(mt) {
        refinement_preserves_call_result_readonly(ct,g,l,v.loc,c,k,w,s[y],s[x],a.sig,p.sig);
      } else {
        refinement_preserves_call_result_abstract(ct,g,l,v.loc,c,k,w,s[y],s[x],a.sig,p.sig);
      }
    }
    Restore(ct,s,r,h,g,x,v,w);
  }

  lemma Sound(ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap, st: Stmt, t: SEnv, d: Tree, o: Outcome)
    requires wf_r_config(ct,s,r,h) && stmt_typing(ct,s,mt,st,t) && Run(ct,r,h,st,d,o)
    ensures o.tag != MUTATIONEXP
    ensures o.tag == OK ==> wf_r_config(ct,t,o.env,o.heap)
    decreases d
  {
    assert eval_stmt(ct,r,h,st,o.tag,o.env,o.heap);
    match st
    case SSkip => preservation_skip(ct,s,mt,r,h,t);
    case SLocal(a,x) => preservation_local_ok(ct,s,mt,r,h,a,x,o.env,o.heap,t);
    case SVarAss(x,e) =>
      if o.tag == OK { preservation_varass_ok(ct,s,mt,r,h,x,e,o.env,o.heap,t); }
    case SFldWrite(x,f,y) => WriteOK(ct,s,mt,r,h,x,f,y,t,o);
    case SNew(x,b,c,zs) => preservation_new_ok(ct,s,mt,r,h,x,b,c,zs,o.env,o.heap,t);
    case SCall(x,m,y,zs) =>
      if r.vars[y].Iot? {
        var l := r.vars[y].loc;
        var c := h[l].rt.c;
        var vs := runtime_lookup_list(r,zs).item;
        var a := d.md;
        var dc,out := typed_call_target(ct,s,mt,r,h,x,m,y,zs,t,vs,l,c,a);
        Sound(ct,Params(a.sig),a.sig.scope,Frame(l,vs),h,a.body.code,out,d.body,d.endState);
        if o.tag == OK {
          FinishCall(ct,s,mt,r,h,x,m,y,zs,t,vs,l,c,a,out,d.body,d.endState,o);
        }
      }
    case SSeq(a,b) =>
      var mid :| stmt_typing(ct,s,mt,a,mid) && stmt_typing(ct,mid,mt,b,t);
      Sound(ct,s,mt,r,h,a,mid,d.left,d.mid);
      if d.mid.tag == OK { Sound(ct,mid,mt,d.mid.env,d.mid.heap,b,t,d.right,o); }
  }
  lemma preservation_pico(ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap, st: Stmt, u: REnv, g: Heap, t: SEnv)
    requires wf_r_config(ct,s,r,h) && stmt_typing(ct,s,mt,st,t) && eval_stmt(ct,r,h,st,OK,u,g)
    ensures wf_r_config(ct,t,u,g)
  {
    var d :| Run(ct,r,h,st,d,Out(OK,u,g));
    Sound(ct,s,mt,r,h,st,t,d,Out(OK,u,g));
  }
}
