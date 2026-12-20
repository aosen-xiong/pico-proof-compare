module CallColors {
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

  lemma RootArg(p: Stack, a: nat, b: nat, u: Q, v: Q, q: Q)
    requires Tag(p,u,a) && Tag(p,v,b) && RDMBot(q)
    requires Sub(v,vpa_mutability_qq_readonly_state(u,q))
    ensures b == a
  {}
  lemma EnterArg(p: Stack, z: Paint, ct: CT, s: SEnv, mt: Scope, r: REnv, y: Var, zs: seq<Var>, vs: Values,
                 l: Loc, ts: SEnv, a: MethodSig, b: MethodSig, i: nat)
    requires Env(p,z,s,r) && Readonly(mt) && runtime_getVal(r,y) == Some(Iot(l))
    requires static_getType_list(s,zs) == Some(ts) && runtime_lookup_list(r,zs) == Some(vs)
    requires Refines(ct,a,b) && i < |a.params| && a.params[i].q == RDM
    requires Forall2((u: Ty, t: Ty) => Qualified(ct,u,CallView(mt,s[y],t)),ts,b.params)
    ensures i < |vs| && (vs[i].Iot? ==> z(vs[i].loc) == z(l))
  {
    var rest :| Chain(ct,a,b,rest);
    ParamFacts(ct,a,b,rest,i);
    runtime_lookup_list_preserves_length(r,zs,vs);
    static_getType_list_preserves_length(s,zs,ts);
    Argument(p,z,s,r,zs,vs,ts,i);
    assert Mark(p,z,r.vars[y],s[y]);
    assert Qualified(ct,ts[i],CallView(mt,s[y],b.params[i]));
    if vs[i].Iot? { RootArg(p,z(l),z(vs[i].loc),s[y].q,ts[i].q,b.params[i].q); }
  }

  lemma EntryMark(p: Stack, z: Paint, l: Loc, v: Value, t: Ty)
    requires Nonmutable(t.q)
    requires v.Iot? && t.q == Imm ==> z(v.loc) == 0
    requires v.Iot? && t.q == RDM ==> z(v.loc) == z(l)
    ensures Mark([z(l)]+p,Raise(z),v,t)
  {}
  lemma Enter(p: Stack, z: Paint, ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap, x: Var, m: MethodName, y: Var,
                          zs: seq<Var>, t: SEnv, vs: Values, l: Loc, c: ClassName, a: Method)
    requires wf_r_config(ct,s,r,h) && stmt_typing(ct,s,mt,SCall(x,m,y,zs),t)
    requires runtime_getVal(r,y) == Some(Iot(l)) && r_basetype(h,l) == Some(c)
    requires FindMethodWithName(ct,c,m,a) && runtime_lookup_list(r,zs) == Some(vs)
    requires Readonly(mt) && Env(p,z,s,r) && Colored(p,z,ct,h)
    ensures Env([z(l)]+p,Raise(z),Params(a.sig),Frame(l,vs))
    ensures Context([z(l)]+p,Frame(l,vs),h)
  {
    typed_safe_call_runtime_no_mutable_roots(ct,s,mt,r,h,x,m,y,zs,t,l,c,a);
    var dc,out := typed_call_target(ct,s,mt,r,h,x,m,y,zs,t,vs,l,c,a);
    var ts,b := CallPremises(ct,s,mt,x,m,y,zs,t);
    runtime_call_signature_refines(ct,s,r,h,y,s[y],l,c,m,a,b);
    var u := Frame(l,vs);
    var ps := Params(a.sig);
    var k := h[l].rt.q;
    if k == Imm_r { assert z(l) == 0; }
    forall i: nat | i < |ps| ensures Mark([z(l)]+p,Raise(z),u.vars[i],ps[i])
    {
      if i > 0 {
        assert a.sig.params[i-1] in a.sig.params;
        assert Nonmutable(a.sig.params[i-1].q);
        if ps[i].q == RDM {
          EnterArg(p,z,ct,s,mt,r,y,zs,vs,l,ts,a.sig,b.sig,i-1);
          assert u.vars[i] == vs[i-1];
          if u.vars[i].Iot? { assert z(u.vars[i].loc) == z(l); }
        }
      }
      assert Nonmutable(ps[i].q);
      if u.vars[i].Iot? && ps[i].q == Imm {
        assert Typed(ct,h,u.vars[i],ps[i],k);
        assert h[u.vars[i].loc].rt.q == Imm_r;
        assert z(u.vars[i].loc) == 0;
      }
      EntryMark(p,z,l,u.vars[i],ps[i]);
    }
  }
  lemma LowerTag(p: Stack, ct: CT, a: MethodSig, b: MethodSig, q: QR, k: QR, u: Q, v: Q, x: nat, y: nat)
    requires Refines(ct,a,b) && qualifier_typable_context(q,a.ret.q,k) && qualifier_typable_context(q,b.ret.q,k)
    requires Tag([x]+p,a.ret.q,y) && (k == Imm_r ==> x == 0) && Tag(p,u,x)
    requires Sub(vpa_mutability_qq_readonly_state(u,b.ret.q),v)
    ensures Tag(p,v,Down(x,y))
  {
    var rest :| Chain(ct,a,b,rest);
    ChainFacts(ct,a,b,rest);
    assert b.ret.q != Bot;
    if b.ret.q == RDM {
      assert Concrete(a.ret.q);
      if a.ret.q == Imm { assert k == Imm_r; }
      assert Down(x,y) == x;
    }
    if b.ret.q == Mut { assert Down(x,y) == x; }
    if b.ret.q == Imm { assert Down(x,y) == 0; }
  }

  lemma ParentReturn(ct: CT, g: Heap, l: Loc, j: Loc, a: MethodSig, b: MethodSig, k: QR)
    requires wf_class_table(ct) && wf_heap(ct,g) && r_muttype(g,l) == Some(k)
    requires Refines(ct,a,b) && Base(ct,g[l].rt.c,a.recv.c) && wf_r_typable(ct,g,j,a.ret,k)
    ensures wf_r_typable(ct,g,j,b.ret,k)
  {
    var c := g[l].rt.c;
    assert wf_obj(ct,g,l);
    forall d: ClassName, q: QC | Base(ct,c,d) && bound(ct,d) == Some(q)
      ensures vpa_mutability_runtime_bound_agree(k,q)
    { runtime_qualifier_agrees_with_super_bound(ct,c,d,k,q); }
    refinement_preserves_return_typability(ct,g,j,c,k,a,b);
  }
  lemma Inverse(a: nat, b: nat)
    ensures Down(a,Up(b)) == b
  { if b == 0 {} }
  lemma RoundTrip(z: Paint, n: Paint, h: Heap, a: nat)
    requires Retains(h,Raise(z),n)
    ensures Retains(h,z,Lower(a,n))
  {
    forall i: nat | i < |h| ensures Lower(a,n)(i) == z(i)
    { assert n(i) == Raise(z)(i); Inverse(a,z(i)); assert n(i) == Up(z(i)); assert Lower(a,n)(i) == Down(a,n(i)); }
  }
  lemma Exit(p: Stack, z: Paint, n: Paint, ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap, x: Var, m: MethodName, y: Var,
                          zs: seq<Var>, t: SEnv, vs: Values, l: Loc, c: ClassName, a: Method,
             out: SEnv, body: Tree, b: Outcome, o: Outcome)
    requires wf_r_config(ct,s,r,h) && stmt_typing(ct,s,mt,SCall(x,m,y,zs),t)
    requires runtime_getVal(r,y) == Some(Iot(l)) && r_basetype(h,l) == Some(c)
    requires FindMethodWithName(ct,c,m,a) && runtime_lookup_list(r,zs) == Some(vs)
    requires Readonly(mt) && Env(p,z,s,r) && Colored(p,z,ct,h)
    requires Base(ct,c,a.sig.recv.c) && stmt_typing(ct,Params(a.sig),a.sig.scope,a.body.code,out)
    requires a.body.result < |out| && Qualified(ct,out[a.body.result],a.sig.ret)
    requires Run(ct,Frame(l,vs),h,a.body.code,body,b) && wf_r_config(ct,out,b.env,b.heap)
    requires Return(r,x,a,b,o) && o.tag == OK
    requires Retains(h,Raise(z),n) && Colored([z(l)]+p,n,ct,b.heap) && Env([z(l)]+p,n,out,b.env)
    ensures Retains(h,z,Lower(z(l),n)) && Colored(p,Lower(z(l),n),ct,o.heap)
    ensures Env(p,Lower(z(l),n),t,o.env)
  {
    hide Colored, Retains, Raise, Lower, Run, stmt_typing;
    var w := Lower(z(l),n);
    RoundTrip(z,n,h,z(l));
    Drop(p,n,ct,b.heap,z(l));
    Reuse(p,z,w,ct,s,r,h);
    var ts,md := CallPremises(ct,s,mt,x,m,y,zs,t);
    runtime_call_signature_refines(ct,s,r,h,y,s[y],l,c,m,a,md);
    var k := h[l].rt.q;
    var g := b.heap;
    var j := a.body.result;
    var v := b.env.vars[j];
    assert b.tag == OK;
    Receiver(ct,Params(a.sig),a.sig.scope,Frame(l,vs),h,a.body.code,out,body,b);
    RunExtends(ct,Frame(l,vs),h,a.body.code,body,b);
    assert b.env.vars[0] == Iot(l) && g[l].rt == h[l].rt;
    if v.Iot? {
      assert Typed(ct,g,b.env.vars[j],out[j],k);
      wf_r_typable_subtype(ct,g,v.loc,out[j],a.sig.ret,k);
      ParentReturn(ct,g,l,v.loc,a.sig,md.sig,k);
      assert Mark([z(l)]+p,n,b.env.vars[j],out[j]);
      assert Sub(out[j].q,a.sig.ret.q);
      assert Tag([z(l)]+p,a.sig.ret.q,n(v.loc));
      assert Mark(p,z,r.vars[y],s[y]);
      if k == Imm_r { assert z(l) == 0 by { reveal Colored; } }
      assert Sub(vpa_mutability_qq_readonly_state(s[y].q,md.sig.ret.q),s[x].q);
      LowerTag(p,ct,a.sig,md.sig,g[v.loc].rt.q,k,s[y].q,s[x].q,z(l),n(v.loc));
    }
    assert Mark(p,w,v,s[x]) by { reveal Lower; }
    Updated(p,w,s,r,x,v);
  }
}
