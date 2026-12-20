module FrameColors {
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

  // 0 denotes immutable or initially protected objects, 1 the current
  // frame's mutable objects. Larger numbers encode suspended frames.
  type Paint = nat -> nat
  type Stack = seq<nat>
  function Up(a: nat): nat { if a == 0 then 0 else a+1 }
  function Down(a: nat, b: nat): nat { if b == 0 then 0 else if b == 1 then a else b-1 }
  function Root(p: Stack): nat { if p == [] then 0 else Up(p[0]) }
  predicate Link(p: Stack, a: nat, b: nat)
    decreases |p|
  {
    (a == 1 ==> b == 1) &&
    (p == [] || Link(p[1..],Down(p[0],a),Down(p[0],b)))
  }
  lemma Links(p: Stack, a: nat)
    ensures Link(p,a,a) && Link(p,0,a)
    decreases |p|
  {
    if p != [] { Links(p[1..],Down(p[0],a)); }
  }
  lemma RootLink(p: Stack)
    ensures Link(p,Root(p),1)
  {
    if p == [] { Links(p,1); }
    else { Links(p[1..],p[0]); }
  }
  predicate Tag(p: Stack, q: Q, a: nat) {
    q != Bot && (q == Mut ==> a == 1) && (q == Imm ==> a == 0) && (q == RDM ==> a == Root(p))
  }
  predicate Edge(p: Stack, a: nat, b: nat, q: QF) {
    (q == Mut_f ==> Link(p,a,b)) && (q == RDM_f ==> a == b) && (q == Imm_f ==> b == 0)
  }
  function Fresh(p: Stack, b: QC): nat {
    if b == Mut_c then 1 else if b == Imm_c then 0 else Root(p)
  }
  ghost predicate Mark(p: Stack, z: Paint, v: Value, a: Ty) {
    v.Null_a? || Tag(p,a.q,z(v.loc))
  }
  ghost predicate Env(p: Stack, z: Paint, s: SEnv, r: REnv) {
    |s| == |r.vars| && forall i: nat :: i < |s| ==> Mark(p,z,r.vars[i],s[i])
  }
  ghost predicate Colored(p: Stack, z: Paint, ct: CT, h: Heap) {
    (forall i: nat :: i < |h| && h[i].rt.q == Imm_r ==> z(i) == 0) &&
    (forall i: nat, f: nat, j: nat, fd: Field ::
      i < |h| && FieldLookup(ct,h[i].rt.c,f,fd) && getVal(h[i].fields,f) == Some(Iot(j)) ==>
      Edge(p,z(i),z(j),fd.ft.q))
  }
  ghost predicate Context(p: Stack, r: REnv, h: Heap) {
    forall i: nat :: get_this_var_mapping(r.vars) == Some(i) && r_muttype(h,i) == Some(Imm_r) ==> Root(p) == 0
  }
  ghost predicate Retains(h: Heap, z: Paint, w: Paint) {
    forall i: nat :: i < |h| ==> w(i) == z(i)
  }
  ghost function Raise(z: Paint): Paint { (i: nat) => Up(z(i)) }
  ghost function Lower(a: nat, z: Paint): Paint { (i: nat) => Down(a,z(i)) }

  lemma Lift(p: Stack, z: Paint, ct: CT, h: Heap, a: nat)
    requires Colored(p,z,ct,h)
    ensures Colored([a]+p,Raise(z),ct,h)
  {
    assert ([a]+p)[1..] == p;
    forall i: nat, f: nat, j: nat, fd: Field |
      i < |h| && FieldLookup(ct,h[i].rt.c,f,fd) && getVal(h[i].fields,f) == Some(Iot(j))
      ensures Edge([a]+p,Raise(z)(i),Raise(z)(j),fd.ft.q)
    {
      assert Edge(p,z(i),z(j),fd.ft.q);
      assert Down(a,Up(z(i))) == z(i) && Down(a,Up(z(j))) == z(j);
    }
  }
  lemma Drop(p: Stack, z: Paint, ct: CT, h: Heap, a: nat)
    requires Colored([a]+p,z,ct,h)
    ensures Colored(p,Lower(a,z),ct,h)
  {
    assert ([a]+p)[1..] == p;
    forall i: nat, f: nat, j: nat, fd: Field |
      i < |h| && FieldLookup(ct,h[i].rt.c,f,fd) && getVal(h[i].fields,f) == Some(Iot(j))
      ensures Edge(p,Lower(a,z)(i),Lower(a,z)(j),fd.ft.q)
    { assert Edge([a]+p,z(i),z(j),fd.ft.q); }
  }
  lemma TagRead(p: Stack, a: nat, b: nat, q: Q, g: QF)
    requires Tag(p,q,a) && Edge(p,a,b,g)
    ensures Tag(p,vpa_mutability_stype_fld_readonly_state(q,g),b)
  {}
  lemma TagWrite(p: Stack, a: nat, b: nat, q: Q, v: Q, g: QF)
    requires Tag(p,q,a) && Tag(p,v,b) && Sub(v,vpa_mutability_stype_fld_readonly_state(q,g))
    ensures Edge(p,a,b,g)
  { Links(p,a); }
  lemma TagNew(p: Stack, b: QC, c: QC, v: Q, t: Q, g: QF, a: nat)
    requires Tag(p,v,a) && vpa_mutability_bound(Qc(b),c) == Qc(b)
    requires Sub(v,vpa_mutability_qq_abstract_state(Qc(b),t))
    requires Sub(vpa_mutability_qq_abstract_state(Qc(c),t),vpa_mutability_constructor_fld(c,g))
    ensures Edge(p,Fresh(p,b),a,g)
  {
    Links(p,1);
    RootLink(p);
  }

  lemma Updated(p: Stack, z: Paint, s: SEnv, r: REnv, x: Var, v: Value)
    requires Env(p,z,s,r) && x < |s| && Mark(p,z,v,s[x])
    ensures Env(p,z,s,update_r_env_value(r,x,v))
  {
    forall i: nat | i < |s| ensures Mark(p,z,update_r_env_value(r,x,v).vars[i],s[i])
    { if i != x { assert Mark(p,z,r.vars[i],s[i]); } }
  }
  lemma Reuse(p: Stack, z: Paint, w: Paint, ct: CT, s: SEnv, r: REnv, h: Heap)
    requires Env(p,z,s,r) && wf_r_config(ct,s,r,h) && Retains(h,z,w)
    ensures Env(p,w,s,r)
  {
    forall i: nat | i < |s| ensures Mark(p,w,r.vars[i],s[i])
    {
      assert Mark(p,z,r.vars[i],s[i]);
      if r.vars[i].Iot? {
        assert Typed(ct,h,r.vars[i],s[i],h[r.vars[0].loc].rt.q);
        assert w(r.vars[i].loc) == z(r.vars[i].loc);
      }
    }
  }
  lemma ReadColor(p: Stack, z: Paint, ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap, e: Expr, v: Value, t: Ty)
    requires Readonly(mt) && wf_r_config(ct,s,r,h) && expr_has_type(ct,s,mt,e,t) && Read(r,h,e) == Some((v,OK))
    requires Env(p,z,s,r) && Colored(p,z,ct,h)
    ensures Mark(p,z,v,t)
  {
    match e
    case ENull =>
    case EVar(x) => assert Mark(p,z,r.vars[x],s[x]);
    case EField(x,f) =>
      if v.Iot? {
        var fd :| FieldLookup(ct,s[x].c,f,fd) && t == FieldView(mt,s[x].q,fd);
        var l := r.vars[x].loc;
        runtime_value_base_subtype(ct,s,r,h,x,s[x],l,h[l].rt.c);
        field_inheritance_subtyping(ct,h[l].rt.c,s[x].c,f,fd);
        assert getVal(h[l].fields,f) == Some(Iot(v.loc));
        assert Edge(p,z(l),z(v.loc),fd.ft.q);
        assert Mark(p,z,r.vars[x],s[x]);
        TagRead(p,z(l),z(v.loc),s[x].q,fd.ft.q);
      }
  }
  lemma WriteColor(p: Stack, z: Paint, ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap,
                   x: Var, j: Var, y: Var, t: SEnv, o: Outcome)
    requires Readonly(mt) && wf_r_config(ct,s,r,h) && stmt_typing(ct,s,mt,SFldWrite(x,j,y),t)
    requires Write(ct,r,h,x,j,y,o) && o.tag == OK
    requires Env(p,z,s,r) && Colored(p,z,ct,h)
    ensures Colored(p,z,ct,o.heap)
  {
    var fd,a := WritePremises(ct,s,mt,x,j,y,t);
    var l := r.vars[x].loc;
    var b :| sf_assignability_rel(ct,h[l].rt.c,j,b) &&
      o == (if runtime_vpa_assignability(h[l].rt.q,b) == Assignable
            then Out(OK,r,update_field(h,l,j,r.vars[y])) else Out(MUTATIONEXP,r,h));
    runtime_value_base_subtype(ct,s,r,h,x,s[x],l,h[l].rt.c);
    field_inheritance_subtyping(ct,h[l].rt.c,s[x].c,j,fd);
    FieldExtends(h,l,j,r.vars[y]);
    assert Mark(p,z,r.vars[x],s[x]) && Mark(p,z,r.vars[y],s[y]);
    if r.vars[y].Iot? { TagWrite(p,z(l),z(r.vars[y].loc),s[x].q,s[y].q,fd.ft.q); }
    var g := o.heap;
    forall i: nat, f: nat, u: nat, e: Field |
      i < |g| && FieldLookup(ct,g[i].rt.c,f,e) && getVal(g[i].fields,f) == Some(Iot(u))
      ensures Edge(p,z(i),z(u),e.ft.q)
    {
      if i == l && j == f {
        field_lookup_deterministic_rel(ct,h[l].rt.c,j,fd,e);
        assert r.vars[y] == Iot(u);
      } else {
        assert getVal(h[i].fields,f) == Some(Iot(u));
        assert FieldLookup(ct,h[i].rt.c,f,e);
      }
    }
  }
  lemma Argument(p: Stack, z: Paint, s: SEnv, r: REnv, zs: seq<Var>, vs: Values, ts: SEnv, i: nat)
    requires Env(p,z,s,r) && static_getType_list(s,zs) == Some(ts) && runtime_lookup_list(r,zs) == Some(vs)
    requires i < |vs|
    ensures i < |ts| && Mark(p,z,vs[i],ts[i])
  {
    runtime_lookup_list_preserves_length(r,zs,vs);
    static_getType_list_preserves_length(s,zs,ts);
    LookupAt((x: Var) => runtime_getVal(r,x),zs,vs,i);
    LookupAt((x: Var) => static_getType(s,x),zs,ts,i);
    assert Mark(p,z,r.vars[zs[i]],s[zs[i]]);
  }
  lemma OldEdge(ct: CT, h: Heap, i: Loc, f: Var, j: Loc)
    requires wf_heap(ct,h) && i < |h| && getVal(h[i].fields,f) == Some(Iot(j))
    ensures j < |h|
  {
    var fs := ObjectFields(ct,h,i);
    assert FieldOK(ct,h,h[i].rt.q,h[i].fields[f],fs[f]);
  }

  ghost predicate Points(vs: Values, f: nat, j: nat) { getVal(vs,f) == Some(Iot(j)) }
  ghost predicate FreshEdges(p: Stack, w: Paint, ct: CT, h: Heap, a: Obj) {
    forall f: nat, j: nat, fd: Field ::
      FieldLookup(ct,a.rt.c,f,fd) && Points(a.fields,f,j) ==>
      Edge(p,w(|h|),w(j),fd.ft.q)
  }
  lemma Append(p: Stack, z: Paint, w: Paint, ct: CT, h: Heap, a: Obj)
    requires Colored(p,z,ct,h) && wf_heap(ct,h) && Retains(h,z,w)
    requires a.rt.q == Imm_r ==> w(|h|) == 0
    requires FreshEdges(p,w,ct,h,a)
    ensures Colored(p,w,ct,h+[a])
  {
    var g := h+[a];
    forall i: nat | i < |g| && g[i].rt.q == Imm_r ensures w(i) == 0
    { if i < |h| { assert h[i].rt.q == Imm_r; assert w(i) == z(i); } }
    forall i: nat, f: nat, j: nat, fd: Field |
      i < |g| && FieldLookup(ct,g[i].rt.c,f,fd) && getVal(g[i].fields,f) == Some(Iot(j))
      ensures Edge(p,w(i),w(j),fd.ft.q)
    {
      if i < |h| {
        assert h[i] == g[i];
        OldEdge(ct,h,i,f,j);
        assert Edge(p,z(i),z(j),fd.ft.q);
      }
    }
  }
  lemma Init(p: Stack, z: Paint, ct: CT, s: SEnv, r: REnv, h: Heap, c: ClassName, b: QC,
             zs: seq<Var>, ts: SEnv, vs: Values, cs: CtorSig, f: Var, j: Loc, fd: Field)
    requires wf_r_config(ct,s,r,h) && Env(p,z,s,r) && wf_constructor(ct,c,cs)
    requires static_getType_list(s,zs) == Some(ts) && runtime_lookup_list(r,zs) == Some(vs)
    requires vpa_mutability_bound(Qc(b),cs.b) == Qc(b)
    requires Forall2((t: Ty, u: Ty) => Qualified(ct,t,Adapt(b,u)),ts,cs.params)
    requires FieldLookup(ct,c,f,fd) && getVal(vs,f) == Some(Iot(j))
    ensures j < |h| && Edge(p,Fresh(p,b),z(j),fd.ft.q)
  {
    var fs :| CollectFields(ct,c,fs) && |cs.params| == |fs| &&
      Forall2((t: Ty, a: Field) => Qualified(ct,Adapt(cs.b,t),
        Ty(vpa_mutability_constructor_fld(cs.b,a.ft.q),a.ft.c)),cs.params,fs);
    var gs :| CollectFields(ct,c,gs) && gget(gs,f) == Some(fd);
    collect_fields_deterministic_rel(ct,c,fs,gs);
    Argument(p,z,s,r,zs,vs,ts,f);
    runtime_lookup_list_preserves_wf_values(ct,r,h,zs,vs);
    assert Iot(j) in vs;
    assert Qualified(ct,ts[f],Adapt(b,cs.params[f]));
    assert Qualified(ct,Adapt(cs.b,cs.params[f]),Ty(vpa_mutability_constructor_fld(cs.b,fd.ft.q),fd.ft.c));
    TagNew(p,b,cs.b,ts[f].q,cs.params[f].q,fd.ft.q,z(j));
  }
  lemma NewPremises(ct: CT, s: SEnv, mt: Scope, x: Var, b: QC, c: ClassName, zs: seq<Var>, t: SEnv)
    returns (ts: SEnv, cs: CtorSig)
    requires stmt_typing(ct,s,mt,SNew(x,b,c,zs),t)
    ensures 0 < x < |s| && t == s && static_getType_list(s,zs) == Some(ts)
    ensures constructor_sig_lookup(ct,c) == Some(cs) && vpa_mutability_bound(Qc(b),cs.b) == Qc(b)
    ensures Forall2((a: Ty, u: Ty) => Qualified(ct,a,Adapt(b,u)),ts,cs.params)
    ensures Qualified(ct,Ty(Qc(b),c),s[x])
  {
    ts,cs :| static_getType_list(s,zs) == Some(ts) &&
        constructor_sig_lookup(ct,c) == Some(cs) &&
        vpa_mutability_bound(Qc(b),cs.b) == Qc(b) &&
        Forall2((a: Ty, u: Ty) => Qualified(ct,a,Adapt(b,u)),ts,cs.params) &&
        Qualified(ct,Ty(Qc(b),c),s[x]);
  }
  lemma FreshImm(p: Stack, b: QC, k: QR)
    requires k == Imm_r ==> Root(p) == 0
    ensures vpa_mutability_object_creation(k,b) == Imm_r ==> Fresh(p,b) == 0
  {}
  lemma NewColor(p: Stack, z: Paint, ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap,
                 x: Var, b: QC, c: ClassName, zs: seq<Var>, t: SEnv, d: Tree, o: Outcome) returns (w: Paint)
    requires wf_r_config(ct,s,r,h) && stmt_typing(ct,s,mt,SNew(x,b,c,zs),t) && Run(ct,r,h,SNew(x,b,c,zs),d,o)
    requires Context(p,r,h) && Env(p,z,s,r) && Colored(p,z,ct,h)
    ensures Retains(h,z,w) && Colored(p,w,ct,o.heap) && Env(p,w,t,o.env)
  {
    var ts,cs := NewPremises(ct,s,mt,x,b,c,zs,t);
    constructor_lookup_wf(ct,c,cs);
    var vs := runtime_lookup_list(r,zs).item;
    var l := r.vars[0].loc;
    var k := h[l].rt.q;
    var a := Obj(RT(vpa_mutability_object_creation(k,b),c),vs);
    w := (i: nat) => if i == |h| then Fresh(p,b) else z(i);
    assert Retains(h,z,w);
    if k == Imm_r {
      assert get_this_var_mapping(r.vars) == Some(l) && r_muttype(h,l) == Some(Imm_r);
      assert Root(p) == 0;
    }
    forall f: nat, j: nat, fd: Field |
      FieldLookup(ct,a.rt.c,f,fd) && Points(a.fields,f,j)
      ensures Edge(p,w(|h|),w(j),fd.ft.q)
    { Init(p,z,ct,s,r,h,c,b,zs,ts,vs,cs,f,j,fd); }
    FreshImm(p,b,k);
    assert w(|h|) == Fresh(p,b);
    assert a.rt.q == Imm_r ==> w(|h|) == 0;
    assert FreshEdges(p,w,ct,h,a);
    Append(p,z,w,ct,h,a);
    Reuse(p,z,w,ct,s,r,h);
    assert Tag(p,Qc(b),Fresh(p,b));
    Updated(p,w,s,r,x,Iot(|h|));
  }
}
