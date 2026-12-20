module Properties {
  import opened Syntax
  import opened Helpers
  import opened Pico
  import opened Typing
  import opened Bigstep
  import opened Subtyping
  import opened ViewpointAdaptation

  lemma EvalExtends(ct: CT, r: REnv, h: Heap, st: Stmt, u: REnv, g: Heap)
    requires eval_stmt(ct,r,h,st,OK,u,g)
    ensures Extends(h,g)
  {
    var d :| Run(ct,r,h,st,d,Out(OK,u,g));
    RunExtends(ct,r,h,st,d,Out(OK,u,g));
  }
  lemma eval_stmt_preserves_heap_domain_simple(ct: CT, r: REnv, h: Heap, st: Stmt, u: REnv, g: Heap)
    requires eval_stmt(ct,r,h,st,OK,u,g)
    ensures |h| <= |g|
  { EvalExtends(ct,r,h,st,u,g); }
  lemma runtime_getObj_app_left(h: Heap, o: Obj, x: Loc, a: Obj)
    requires x < |h| && runtime_getObj(h,x) == Some(a)
    ensures runtime_getObj(h+[o],x) == Some(a)
  {}
  lemma eval_stmt_preserves_r_type(ct: CT, r: REnv, h: Heap, st: Stmt, u: REnv, g: Heap, x: Loc, t: RT)
    requires eval_stmt(ct,r,h,st,OK,u,g) && r_type(h,x) == Some(t) && x < |h|
    ensures r_type(g,x) == Some(t)
  { EvalExtends(ct,r,h,st,u,g); }
  lemma eval_stmt_preserves_r_muttype(ct: CT, r: REnv, h: Heap, st: Stmt, u: REnv, g: Heap, x: Loc, q: QR)
    requires eval_stmt(ct,r,h,st,OK,u,g) && r_muttype(h,x) == Some(q) && x < |h|
    ensures r_muttype(g,x) == Some(q)
  { EvalExtends(ct,r,h,st,u,g); }
  lemma eval_stmt_preserves_r_muttype_backwards(ct: CT, r: REnv, h: Heap, st: Stmt, u: REnv, g: Heap, x: Loc, q: QR)
    requires eval_stmt(ct,r,h,st,OK,u,g) && r_muttype(g,x) == Some(q) && x < |h|
    ensures r_muttype(h,x) == Some(q)
  { EvalExtends(ct,r,h,st,u,g); }
  lemma r_basetype_in_dom(ct: CT, h: Heap, x: Loc, c: ClassName)
    requires wf_heap(ct,h) && r_basetype(h,x) == Some(c)
    ensures c < |ct|
  { assert wf_obj(ct,h,x); }
  lemma sq_vpa_tt_eq_qq_abstract_state(a: Ty, b: Ty)
    ensures vpa_mutability_tt_abstract_state(a,b).q == vpa_mutability_qq_abstract_state(a.q,b.q)
  {}
  lemma sq_vpa_tt_eq_qq_readonly_state(a: Ty, b: Ty)
    ensures vpa_mutability_tt_readonly_state(a,b).q == vpa_mutability_qq_readonly_state(a.q,b.q)
  {}
  lemma collect_fields_consistent_through_runtime_static(ct: CT, c: ClassName, d: ClassName,
          fs: seq<Field>, gs: seq<Field>, f: Var, a: Field, b: Field)
    requires wf_class_table(ct) && Base(ct,c,d) && CollectFields(ct,c,fs) && CollectFields(ct,d,gs)
    requires gget(fs,f) == Some(a) && gget(gs,f) == Some(b)
    ensures a == b
  {
    field_inheritance_subtyping(ct,c,d,f,b);
    field_lookup_deterministic_rel(ct,c,f,a,b);
  }
  lemma sf_assignability_consistent_subtype(ct: CT, c: ClassName, d: ClassName, f: Var, a: A, b: A)
    requires wf_class_table(ct) && Base(ct,c,d) && sf_assignability_rel(ct,c,f,a) && sf_assignability_rel(ct,d,f,b)
    ensures a == b
  {
    var fd :| FieldLookup(ct,d,f,fd) && fd.ft.a == b;
    field_inheritance_subtyping(ct,c,d,f,fd);
    sf_assignability_deterministic_rel(ct,c,f,a,b);
  }
  lemma correspondence_to_typable(ct: CT, s: SEnv, r: REnv, h: Heap, i: nat, t: Ty, x: Loc, l: Loc, k: QR)
    requires get_this_var_mapping(r.vars) == Some(l) && r_muttype(h,l) == Some(k)
    requires forall j: nat :: j < |s| ==> j < |r.vars| && Typed(ct,h,r.vars[j],s[j],k)
    requires i < |s| && gget(s,i) == Some(t) && runtime_getVal(r,i) == Some(Iot(x))
    ensures wf_r_typable(ct,h,x,t,k)
  { assert Typed(ct,h,r.vars[i],s[i],k); }
  lemma Forall2_from_nth<T,U>(p: (T,U) -> bool, xs: seq<T>, ys: seq<U>)
    requires |xs| == |ys| && (forall i :: 0 <= i < |xs| ==> p(xs[i],ys[i]))
    ensures Forall2(p,xs,ys)
  {}
  lemma get_this_var_mapping_update_nonzero(vs: Values, x: Var, v: Value)
    requires x != 0
    ensures get_this_var_mapping(update(x,v,vs)) == get_this_var_mapping(vs)
  {}
  lemma get_this_var_mapping_update_vars_nonzero(r: REnv, x: Var, v: Value)
    requires x != 0
    ensures get_this_var_mapping(SetVars(r,update(x,v,r.vars)).vars) == get_this_var_mapping(r.vars)
  {}
  lemma Receiver(ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap, st: Stmt, t: SEnv, d: Tree, o: Outcome)
    requires stmt_typing(ct,s,mt,st,t) && Run(ct,r,h,st,d,o) && o.tag == OK
    ensures get_this_var_mapping(r.vars) == get_this_var_mapping(o.env.vars)
    decreases d
  {
    match st
    case SSeq(a,b) =>
      var mid :| stmt_typing(ct,s,mt,a,mid) && stmt_typing(ct,mid,mt,b,t);
      Receiver(ct,s,mt,r,h,a,mid,d.left,d.mid);
      Receiver(ct,mid,mt,d.mid.env,d.mid.heap,b,t,d.right,o);
    case SLocal(_,_) => get_this_var_mapping_app_null_last(r.vars);
    case _ =>
  }
  lemma eval_stmt_preserves_receiver_addr_mapping_eq(ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap,
                                                     st: Stmt, t: SEnv, u: REnv, g: Heap)
    requires stmt_typing(ct,s,mt,st,t) && eval_stmt(ct,r,h,st,OK,u,g)
    ensures get_this_var_mapping(r.vars) == get_this_var_mapping(u.vars)
  {
    var d :| Run(ct,r,h,st,d,Out(OK,u,g));
    Receiver(ct,s,mt,r,h,st,t,d,Out(OK,u,g));
  }
  lemma eval_stmt_preserves_receiver_addr_typed(ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap,
                                               st: Stmt, t: SEnv, u: REnv, g: Heap, l: Loc)
    requires stmt_typing(ct,s,mt,st,t) && eval_stmt(ct,r,h,st,OK,u,g) && get_this_var_mapping(r.vars) == Some(l)
    ensures get_this_var_mapping(u.vars) == Some(l)
  { eval_stmt_preserves_receiver_addr_mapping_eq(ct,s,mt,r,h,st,t,u,g); }
  lemma eval_stmt_preserves_receiver_addr_typed_backwards(ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap,
                                                         st: Stmt, t: SEnv, u: REnv, g: Heap, l: Loc)
    requires wf_r_config(ct,s,r,h) && stmt_typing(ct,s,mt,st,t) && eval_stmt(ct,r,h,st,OK,u,g)
    requires get_this_var_mapping(u.vars) == Some(l)
    ensures get_this_var_mapping(r.vars) == Some(l)
  { eval_stmt_preserves_receiver_addr_mapping_eq(ct,s,mt,r,h,st,t,u,g); }

  lemma get_this_exists_from_wf_r_config(ct: CT, s: SEnv, r: REnv, h: Heap)
    requires wf_r_config(ct,s,r,h)
    ensures exists l :: get_this_var_mapping(r.vars) == Some(l)
  { assert get_this_var_mapping(r.vars) == Some(r.vars[0].loc); }
  lemma receiver_mutability_exists_wf_renv(ct: CT, r: REnv, h: Heap, l: Loc)
    requires wf_renv(ct,r,h) && get_this_var_mapping(r.vars) == Some(l)
    ensures exists k :: r_muttype(h,l) == Some(k)
  { assert r_muttype(h,l) == Some(h[l].rt.q); }
  lemma r_muttype_update_field_preserve(h: Heap, x: Loc, f: Var, v: Value, l: Loc)
    ensures r_muttype(update_field(h,x,f,v),l) == r_muttype(h,l)
  { FieldExtends(h,x,f,v); }
  lemma r_muttype_app_preserve_old(h: Heap, o: Obj, l: Loc)
    requires l < |h|
    ensures r_muttype(h+[o],l) == r_muttype(h,l)
  {}
  lemma r_muttype_app_preserve_old_Some(h: Heap, o: Obj, l: Loc, q: QR)
    requires l < |h| && r_muttype(h+[o],l) == Some(q)
    ensures r_muttype(h,l) == Some(q)
  {}
  lemma preservation_skip(ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap, t: SEnv)
    requires stmt_typing(ct,s,mt,SSkip,t) && wf_r_config(ct,s,r,h)
    ensures wf_r_config(ct,t,r,h)
  {}
  lemma Config(ct: CT, s: SEnv, r: REnv, h: Heap, k: QR)
    requires wf_class_table(ct) && wf_heap(ct,h) && wf_senv(ct,s) && |s| == |r.vars|
    requires r.vars[0].Iot? && r_muttype(h,r.vars[0].loc) == Some(k)
    requires forall i: nat :: i < |s| ==> Typed(ct,h,r.vars[i],s[i],k)
    ensures wf_r_config(ct,s,r,h)
  {
    forall v | v in r.vars ensures v.Null_a? || v.loc < |h|
    {
      var i :| 0 <= i < |r.vars| && r.vars[i] == v;
      assert Typed(ct,h,r.vars[i],s[i],k);
    }
    assert wf_renv(ct,r,h);
  }
  lemma preservation_local_ok(ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap, a: Ty, x: Var,
                              u: REnv, g: Heap, t: SEnv)
    requires wf_r_config(ct,s,r,h) && stmt_typing(ct,s,mt,SLocal(a,x),t)
    requires eval_stmt(ct,r,h,SLocal(a,x),OK,u,g)
    ensures wf_r_config(ct,t,u,g)
  {
    var d :| Run(ct,r,h,SLocal(a,x),d,Out(OK,u,g));
    var k := h[r.vars[0].loc].rt.q;
    forall i: nat | i < |t| ensures Typed(ct,h,u.vars[i],t[i],k)
    { if i < |s| { assert Typed(ct,h,r.vars[i],s[i],k); } }
    assert wf_senv(ct,t);
    Config(ct,t,u,g,k);
  }
  lemma Restore(ct: CT, s: SEnv, r: REnv, h: Heap, g: Heap, x: Var, v: Value, k: QR)
    requires wf_r_config(ct,s,r,h) && Extends(h,g) && wf_heap(ct,g)
    requires k == h[r.vars[0].loc].rt.q && 0 < x < |s| && Typed(ct,g,v,s[x],k)
    ensures wf_r_config(ct,s,update_r_env_value(r,x,v),g)
  {
    var u := update_r_env_value(r,x,v);
    forall i: nat | i < |s| ensures Typed(ct,g,u.vars[i],s[i],k)
    {
      if i != x {
        assert Typed(ct,h,r.vars[i],s[i],k);
        if r.vars[i].Iot? { assert h[r.vars[i].loc].rt == g[r.vars[i].loc].rt; }
      }
    }
    Config(ct,s,u,g,k);
  }
  lemma preservation_varass_ok(ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap, x: Var, e: Expr,
                               u: REnv, g: Heap, t: SEnv)
    requires wf_r_config(ct,s,r,h) && stmt_typing(ct,s,mt,SVarAss(x,e),t)
    requires eval_stmt(ct,r,h,SVarAss(x,e),OK,u,g)
    ensures wf_r_config(ct,t,u,g)
  {
    var d :| Run(ct,r,h,SVarAss(x,e),d,Out(OK,u,g));
    var a :| expr_has_type(ct,s,mt,e,a) && Qualified(ct,a,s[x]);
    var l := r.vars[0].loc;
    var k := h[l].rt.q;
    var v := Read(r,h,e).item.0;
    expr_eval_preservation(ct,s,mt,r,h,e,v,r,h,a,l,k);
    if v.Iot? { wf_r_typable_subtype(ct,h,v.loc,a,s[x],k); }
    Restore(ct,s,r,h,h,x,v,k);
  }

  lemma KeepField(ct: CT, h: Heap, g: Heap, k: QR, v: Value, fd: Field)
    requires Extends(h,g) && FieldOK(ct,h,k,v,fd)
    ensures FieldOK(ct,g,k,v,fd)
  { if v.Iot? { assert g[v.loc].rt == h[v.loc].rt; } }
  lemma ObjectFields(ct: CT, h: Heap, x: Loc) returns (fs: seq<Field>)
    requires wf_obj(ct,h,x)
    ensures x < |h| && CollectFields(ct,h[x].rt.c,fs) && |fs| == |h[x].fields|
    ensures forall i: nat :: i < |fs| ==> FieldOK(ct,h,h[x].rt.q,h[x].fields[i],fs[i])
  {
    fs :| CollectFields(ct,h[x].rt.c,fs) &&
      Forall2((v: Value, a: Field) => FieldOK(ct,h,h[x].rt.q,v,a),h[x].fields,fs);
  }
  lemma BuildObject(ct: CT, g: Heap, x: Loc, fs: seq<Field>)
    requires x < |g| && wf_rtypeuse(ct,g[x].rt.q,g[x].rt.c)
    requires CollectFields(ct,g[x].rt.c,fs) && |fs| == |g[x].fields|
    requires forall i: nat :: i < |fs| ==> FieldOK(ct,g,g[x].rt.q,g[x].fields[i],fs[i])
    ensures wf_obj(ct,g,x)
  {
    assert Forall2((v: Value, a: Field) => FieldOK(ct,g,g[x].rt.q,v,a),g[x].fields,fs);
  }
  lemma KeepObject(ct: CT, h: Heap, g: Heap, x: Loc)
    requires Extends(h,g) && wf_obj(ct,h,x) && h[x] == g[x]
    ensures wf_obj(ct,g,x)
  {
    var fs := ObjectFields(ct,h,x);
    forall i: nat | i < |fs| ensures FieldOK(ct,g,g[x].rt.q,g[x].fields[i],fs[i])
    { KeepField(ct,h,g,h[x].rt.q,h[x].fields[i],fs[i]); }
    BuildObject(ct,g,x,fs);
  }
  lemma UpdateHeap(ct: CT, h: Heap, l: Loc, f: Var, fd: Field, v: Value)
    requires wf_heap(ct,h) && l < |h| && FieldLookup(ct,h[l].rt.c,f,fd)
    requires FieldOK(ct,h,h[l].rt.q,v,fd)
    ensures wf_heap(ct,update_field(h,l,f,v))
  {
    var g := update_field(h,l,f,v);
    FieldExtends(h,l,f,v);
    var fs := ObjectFields(ct,h,l);
    var gs :| CollectFields(ct,h[l].rt.c,gs) && gget(gs,f) == Some(fd);
    collect_fields_deterministic_rel(ct,h[l].rt.c,fs,gs);
    forall i: nat | i < |fs| ensures FieldOK(ct,g,g[l].rt.q,g[l].fields[i],fs[i])
    {
      if i == f { KeepField(ct,h,g,h[l].rt.q,v,fd); }
      else { KeepField(ct,h,g,h[l].rt.q,h[l].fields[i],fs[i]); }
    }
    BuildObject(ct,g,l,fs);
    forall x: Loc | x < |g| ensures wf_obj(ct,g,x)
    { if x != l { KeepObject(ct,h,g,x); } }
  }
  lemma WriteValue(ct: CT, h: Heap, k: QR, l: Loc, t: Ty, mt: Scope, fd: Field, v: Value, u: Ty)
    requires wf_r_typable(ct,h,l,t,k) && Typed(ct,h,v,u,k) && Qualified(ct,u,FieldView(mt,t.q,fd))
    ensures FieldOK(ct,h,h[l].rt.q,v,fd)
  {
    if v.Iot? {
      base_trans(ct,h[v.loc].rt.c,u.c,fd.ft.c);
      assert Sub(u.q,FieldView(mt,t.q,fd).q);
      assert qualifier_typable_heap(h[v.loc].rt.q,vpa_mutability_rec_fld(h[l].rt.q,fd.ft.q));
    }
  }
  lemma KeepConfig(ct: CT, s: SEnv, r: REnv, h: Heap, g: Heap)
    requires wf_r_config(ct,s,r,h) && Extends(h,g) && wf_heap(ct,g)
    ensures wf_r_config(ct,s,r,g)
  {
    var k := h[r.vars[0].loc].rt.q;
      forall i: nat | i < |s| ensures Typed(ct,g,r.vars[i],s[i],k)
      {
        assert Typed(ct,h,r.vars[i],s[i],k);
        if r.vars[i].Iot? { assert h[r.vars[i].loc].rt == g[r.vars[i].loc].rt; }
      }
      Config(ct,s,r,g,k);
  }
  lemma WritePremises(ct: CT, s: SEnv, mt: Scope, x: Var, f: Var, y: Var, t: SEnv) returns (fd: Field, a: A)
    requires stmt_typing(ct,s,mt,SFldWrite(x,f,y),t)
    ensures x < |s| && y < |s| && t == s
    ensures FieldLookup(ct,s[x].c,f,fd) && sf_assignability_rel(ct,s[x].c,f,a)
    ensures Qualified(ct,s[y],FieldView(mt,s[x].q,fd))
    ensures (if Strict(mt) then vpa_assignability_cs_ts(s[x].q,a) else vpa_assignability(s[x].q,a)) == Assignable
  {
      fd,a :| FieldLookup(ct,s[x].c,f,fd) && sf_assignability_rel(ct,s[x].c,f,a) &&
        Qualified(ct,s[y],FieldView(mt,s[x].q,fd)) &&
        (if Strict(mt) then vpa_assignability_cs_ts(s[x].q,a) else vpa_assignability(s[x].q,a)) == Assignable;
  }
  lemma Permission(mt: Scope, q: Q, k: QR, w: QR, a: A)
    requires qualifier_typable_context(w,q,k)
    requires (if Strict(mt) then vpa_assignability_cs_ts(q,a) else vpa_assignability(q,a)) == Assignable
    ensures runtime_vpa_assignability(w,a) == Assignable
  {}
  lemma WriteOK(ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap, x: Var, f: Var, y: Var, t: SEnv, o: Outcome)
    requires wf_r_config(ct,s,r,h) && stmt_typing(ct,s,mt,SFldWrite(x,f,y),t)
    requires Write(ct,r,h,x,f,y,o)
    ensures o.tag != MUTATIONEXP
    ensures o.tag == OK ==> wf_r_config(ct,t,o.env,o.heap)
  {
    assert x < |s| && y < |s| && t == s;
    assert r.vars[x].Null_a? ==> o == Out(NPE,r,h);
    if r.vars[x].Iot? {
      var l := r.vars[x].loc;
      var k := h[r.vars[0].loc].rt.q;
      var fd,a := WritePremises(ct,s,mt,x,f,y,t);
      var b :| sf_assignability_rel(ct,h[l].rt.c,f,b) &&
        o == (if runtime_vpa_assignability(h[l].rt.q,b) == Assignable
              then Out(OK,r,update_field(h,l,f,r.vars[y])) else Out(MUTATIONEXP,r,h));
      assert Typed(ct,h,r.vars[x],s[x],k);
      assert Typed(ct,h,r.vars[y],s[y],k);
      sf_assignability_consistent_subtype(ct,h[l].rt.c,s[x].c,f,b,a);
      Permission(mt,s[x].q,k,h[l].rt.q,b);
      assert o == Out(OK,r,update_field(h,l,f,r.vars[y]));
      field_inheritance_subtyping(ct,h[l].rt.c,s[x].c,f,fd);
      WriteValue(ct,h,k,l,s[x],mt,fd,r.vars[y],s[y]);
      UpdateHeap(ct,h,l,f,fd,r.vars[y]);
      FieldExtends(h,l,f,r.vars[y]);
      KeepConfig(ct,s,r,h,o.heap);
    }
  }
  lemma preservation_fldwrite_ok(ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap, x: Var, f: Var, y: Var, g: Heap, t: SEnv)
    requires wf_r_config(ct,s,r,h) && stmt_typing(ct,s,mt,SFldWrite(x,f,y),t)
    requires eval_stmt(ct,r,h,SFldWrite(x,f,y),OK,r,g)
    ensures wf_r_config(ct,t,r,g)
  {
    var d :| Run(ct,r,h,SFldWrite(x,f,y),d,Out(OK,r,g));
    WriteOK(ct,s,mt,r,h,x,f,y,t,Out(OK,r,g));
  }
  lemma preservation_fldwrite_ok_abstract_state(ct: CT, s: SEnv, r: REnv, h: Heap, x: Var, f: Var, y: Var, g: Heap, t: SEnv)
    requires wf_r_config(ct,s,r,h) && stmt_typing(ct,s,AbstractState,SFldWrite(x,f,y),t)
    requires eval_stmt(ct,r,h,SFldWrite(x,f,y),OK,r,g)
    ensures wf_r_config(ct,t,r,g)
  { preservation_fldwrite_ok(ct,s,AbstractState,r,h,x,f,y,g,t); }
  lemma preservation_fldwrite_ok_readonly_state(ct: CT, s: SEnv, r: REnv, h: Heap, x: Var, f: Var, y: Var, g: Heap, t: SEnv)
    requires wf_r_config(ct,s,r,h) && stmt_typing(ct,s,ReadonlyState,SFldWrite(x,f,y),t)
    requires eval_stmt(ct,r,h,SFldWrite(x,f,y),OK,r,g)
    ensures wf_r_config(ct,t,r,g)
  { preservation_fldwrite_ok(ct,s,ReadonlyState,r,h,x,f,y,g,t); }

  lemma constructor_lookup_wf(ct: CT, c: ClassName, cs: CtorSig)
    requires wf_class_table(ct) && c < |ct| && constructor_sig_lookup(ct,c) == Some(cs)
    ensures wf_constructor(ct,c,cs)
  {
    assert wf_class(ct,ct[c]);
    if ct[c].sig.parent.None? {
      assert cs.params == [];
      assert CollectFields(ct,c,[]);
      assert Forall2((t: Ty, fd: Field) => Qualified(ct,Adapt(cs.b,t),
        Ty(vpa_mutability_constructor_fld(cs.b,fd.ft.q),fd.ft.c)),cs.params,[]);
    }
  }
  lemma constructor_params_field_count(ct: CT, c: ClassName, ctor: Ctor, cs: CtorSig, fs: seq<Field>)
    requires wf_class_table(ct) && c < |ct| && constructor_def_lookup(ct,c) == Some(ctor)
    requires cs == ctor.sig && CollectFields(ct,c,fs)
    ensures |cs.params| == |fs|
  {
    constructor_lookup_wf(ct,c,cs);
    var gs :| CollectFields(ct,c,gs) && |cs.params| == |gs|;
    collect_fields_deterministic_rel(ct,c,fs,gs);
  }
  lemma NewField(ct: CT, h: Heap, k: QR, b: QC, boundQ: QC, v: Value, a: Ty, p: Ty, fd: Field)
    requires Typed(ct,h,v,a,k) && Qualified(ct,a,Adapt(b,p))
    requires Qualified(ct,Adapt(boundQ,p),Ty(vpa_mutability_constructor_fld(boundQ,fd.ft.q),fd.ft.c))
    requires vpa_mutability_bound(Qc(b),boundQ) == Qc(b)
    ensures FieldOK(ct,h,vpa_mutability_object_creation(k,b),v,fd)
  {
    if v.Iot? {
      base_trans(ct,h[v.loc].rt.c,a.c,p.c);
      base_trans(ct,h[v.loc].rt.c,p.c,fd.ft.c);
      assert Sub(a.q,Adapt(b,p).q);
      assert Sub(Adapt(boundQ,p).q,vpa_mutability_constructor_fld(boundQ,fd.ft.q));
    }
  }
  lemma Allocate(ct: CT, h: Heap, c: ClassName, b: QC, k: QR, vs: Values, ts: SEnv, cs: CtorSig)
    requires wf_heap(ct,h) && wf_constructor(ct,c,cs) && c < |ct|
    requires vpa_mutability_bound(Qc(b),cs.b) == Qc(b)
    requires Forall2((v: Value, t: Ty) => Typed(ct,h,v,t,k),vs,ts)
    requires Forall2((t: Ty, p: Ty) => Qualified(ct,t,Adapt(b,p)),ts,cs.params)
    ensures wf_heap(ct,h+[Obj(RT(vpa_mutability_object_creation(k,b),c),vs)])
  {
    var fs :| CollectFields(ct,c,fs) && |cs.params| == |fs| &&
      Forall2((t: Ty, fd: Field) => Qualified(ct,Adapt(cs.b,t),
        Ty(vpa_mutability_constructor_fld(cs.b,fd.ft.q),fd.ft.c)),cs.params,fs);
    var q := vpa_mutability_object_creation(k,b);
    var g := h+[Obj(RT(q,c),vs)];
    assert Extends(h,g);
    forall i: nat | i < |fs| ensures FieldOK(ct,g,q,vs[i],fs[i])
    {
      NewField(ct,h,k,b,cs.b,vs[i],ts[i],cs.params[i],fs[i]);
      KeepField(ct,h,g,q,vs[i],fs[i]);
    }
    assert wf_rtypeuse(ct,q,c);
    BuildObject(ct,g,|h|,fs);
    forall x: Loc | x < |g| ensures wf_obj(ct,g,x)
    { if x < |h| { KeepObject(ct,h,g,x); } }
  }
  lemma preservation_new_ok(ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap, x: Var, b: QC, c: ClassName,
                            zs: seq<Var>, u: REnv, g: Heap, t: SEnv)
    requires wf_r_config(ct,s,r,h) && stmt_typing(ct,s,mt,SNew(x,b,c,zs),t)
    requires eval_stmt(ct,r,h,SNew(x,b,c,zs),OK,u,g)
    ensures wf_r_config(ct,t,u,g)
  {
    var d :| Run(ct,r,h,SNew(x,b,c,zs),d,Out(OK,u,g));
    var ts,cs :| static_getType_list(s,zs) == Some(ts) &&
        constructor_sig_lookup(ct,c) == Some(cs) &&
        vpa_mutability_bound(Qc(b),cs.b) == Qc(b) &&
        Forall2((a: Ty, p: Ty) => Qualified(ct,a,Adapt(b,p)),ts,cs.params) &&
        Qualified(ct,Ty(Qc(b),c),s[x]);
    var l := r.vars[0].loc;
    var k := h[l].rt.q;
    var vs := runtime_lookup_list(r,zs).item;
    constructor_lookup_wf(ct,c,cs);
    runtime_lookup_list_preserves_typing(ct,s,r,h,zs,vs,ts,l,k);
    Allocate(ct,h,c,b,k,vs,ts,cs);
    base_refl(ct,c);
    assert wf_r_typable(ct,g,|h|,Ty(Qc(b),c),k);
    wf_r_typable_subtype(ct,g,|h|,Ty(Qc(b),c),s[x],k);
    Restore(ct,s,r,h,g,x,Iot(|h|),k);
  }

  lemma method_body_well_typed_by_find(ct: CT, c: ClassName, m: MethodName, md: Method)
    requires wf_class_table(ct) && c < |ct| && FindMethodWithName(ct,c,m,md)
    ensures exists t :: stmt_typing(ct,[md.sig.recv]+md.sig.params,md.sig.scope,md.body.code,t)
  {
    var n: nat :| Dispatch(ct,c,m,n) == Some(md);
    var d := DeclaringClass(ct,c,m,md,n);
  }
  lemma wf_method_sig_types(ct: CT, c: ClassName, md: Method)
    requires wf_method(ct,c,md)
    ensures wf_stypeuse(ct,md.sig.recv.q,md.sig.recv.c)
    ensures Forall((t: Ty) => wf_stypeuse(ct,t.q,t.c),md.sig.params)
  {
    var ms := md.sig;
    var out :| stmt_typing(ct,[ms.recv]+ms.params,ms.scope,md.body.code,out);
    stmt_typing_wf_env(ct,[ms.recv]+ms.params,ms.scope,md.body.code,out);
    assert ms.recv in [ms.recv]+ms.params;
    forall t | t in ms.params ensures wf_stypeuse(ct,t.q,t.c)
    { assert t in [ms.recv]+ms.params; }
  }
  lemma method_sig_wf_receiver_by_find(ct: CT, c: ClassName, m: MethodName, md: Method)
    requires wf_class_table(ct) && c < |ct| && FindMethodWithName(ct,c,m,md)
    ensures wf_stypeuse(ct,md.sig.recv.q,md.sig.recv.c)
  {
    var n: nat :| Dispatch(ct,c,m,n) == Some(md);
    var d := DeclaringClass(ct,c,m,md,n);
    wf_method_sig_types(ct,d,md);
  }
  lemma method_sig_wf_parameters_by_find(ct: CT, c: ClassName, m: MethodName, md: Method)
    requires wf_class_table(ct) && c < |ct| && FindMethodWithName(ct,c,m,md)
    ensures Forall((t: Ty) => wf_stypeuse(ct,t.q,t.c),md.sig.params)
  {
    var n: nat :| Dispatch(ct,c,m,n) == Some(md);
    var d := DeclaringClass(ct,c,m,md,n);
    wf_method_sig_types(ct,d,md);
  }
  lemma receiver_mutability_exists_from_bound(h: Heap, l: Loc)
    requires l < |h|
    ensures exists q :: r_muttype(h,l) == Some(q)
  { assert r_muttype(h,l) == Some(h[l].rt.q); }
  lemma static_getType_list_index_strong(s: SEnv, zs: seq<Var>, ts: SEnv, i: nat, j: Var, t: Ty)
    requires mapM((x: Var) => static_getType(s,x),zs) == Some(ts)
    requires gget(zs,i) == Some(j) && gget(ts,i) == Some(t)
    ensures static_getType(s,j) == Some(t)
  { LookupAt((x: Var) => static_getType(s,x),zs,ts,i); }
  lemma static_getType_list_nth_zs(s: SEnv, zs: seq<Var>, ts: SEnv, i: nat, t: Ty)
    requires static_getType_list(s,zs) == Some(ts) && gget(ts,i) == Some(t)
    ensures exists j :: gget(zs,i) == Some(j) && static_getType(s,j) == Some(t)
  {
    static_getType_list_preserves_length(s,zs,ts);
    static_getType_list_index_strong(s,zs,ts,i,zs[i],t);
  }
  lemma runtime_lookup_list_nth_zs(r: REnv, zs: seq<Var>, vs: Values, i: nat, v: Value)
    requires runtime_lookup_list(r,zs) == Some(vs) && gget(vs,i) == Some(v)
    ensures exists j :: gget(zs,i) == Some(j) && runtime_getVal(r,j) == Some(v)
  {
    runtime_lookup_list_preserves_length(r,zs,vs);
    LookupAt((x: Var) => runtime_getVal(r,x),zs,vs,i);
    assert gget(zs,i) == Some(zs[i]);
  }
  lemma runtime_value_base_subtype(ct: CT, s: SEnv, r: REnv, h: Heap, y: Var, t: Ty, l: Loc, c: ClassName)
    requires wf_r_config(ct,s,r,h) && static_getType(s,y) == Some(t)
    requires runtime_getVal(r,y) == Some(Iot(l)) && r_basetype(h,l) == Some(c)
    ensures Base(ct,c,t.c)
  { assert Typed(ct,h,r.vars[y],s[y],h[r.vars[0].loc].rt.q); }
  lemma BoundPath(ct: CT, c: ClassName, d: ClassName, q: QR, p: seq<nat>)
    requires wf_class_table(ct) && Path(ct,c,d,p) && wf_rtypeuse(ct,q,c)
    ensures wf_rtypeuse(ct,q,d)
    decreases |p|
  {
    if p != [] {
      assert wf_class(ct,ct[c]);
      assert p[0] < |ct|;
      assert wf_rtypeuse(ct,q,p[0]);
      BoundPath(ct,p[0],d,q,p[1..]);
    }
  }
  lemma runtime_qualifier_agrees_with_super_bound(ct: CT, c: ClassName, d: ClassName, q: QR, b: QC)
    requires wf_class_table(ct) && Base(ct,c,d) && wf_rtypeuse(ct,q,c) && bound(ct,d) == Some(b)
    ensures vpa_mutability_runtime_bound_agree(q,b)
  {
    var p :| Path(ct,c,d,p);
    BoundPath(ct,c,d,q,p);
  }
  lemma override_parameter_qualifier_typable(q: QR, k: QR, b: QC, p: Q, a: Q)
    requires vpa_mutability_runtime_bound_agree(k,b) && qualifier_typable_context(q,p,k)
    requires Sub(vpa_mutability_qq_abstract_state(Qc(b),p),a)
    ensures qualifier_typable_context(q,a,k)
  {}
  lemma wf_r_typable_override_parameter(ct: CT, h: Heap, l: Loc, p: Ty, a: Ty, k: QR, b: QC)
    requires vpa_mutability_runtime_bound_agree(k,b) && wf_r_typable(ct,h,l,p,k)
    requires Qualified(ct,Adapt(b,p),a)
    ensures wf_r_typable(ct,h,l,a,k)
  {
    base_trans(ct,h[l].rt.c,p.c,a.c);
    override_parameter_qualifier_typable(h[l].rt.q,k,b,p.q,a.q);
  }
  lemma override_return_qualifier_typable(q: QR, k: QR, b: QC, a: Q, p: Q)
    requires vpa_mutability_runtime_bound_agree(k,b) && qualifier_typable_context(q,a,k)
    requires Sub(a,vpa_mutability_qq_abstract_state(Qc(b),p))
    ensures qualifier_typable_context(q,p,k)
  {}
  lemma wf_r_typable_override_return(ct: CT, h: Heap, l: Loc, a: Ty, p: Ty, k: QR, b: QC)
    requires vpa_mutability_runtime_bound_agree(k,b) && wf_r_typable(ct,h,l,a,k)
    requires Qualified(ct,a,Adapt(b,p))
    ensures wf_r_typable(ct,h,l,p,k)
  {
    base_trans(ct,h[l].rt.c,a.c,p.c);
    override_return_qualifier_typable(h[l].rt.q,k,b,a.q,p.q);
  }
  lemma call_return_qualifier_typable_abstract(q: QR, k: QR, w: QR, a: Q, b: Q, c: Q)
    requires qualifier_typable_context(k,a,w) && qualifier_typable_context(q,b,k)
    requires Sub(vpa_mutability_qq_abstract_state(a,b),c)
    ensures qualifier_typable_context(q,c,w)
  {}
  lemma wf_r_typable_call_return_abstract(ct: CT, h: Heap, l: Loc, x: Loc, w: QR, a: Ty, b: Ty, c: Ty, k: QR)
    requires r_muttype(h,l) == Some(k) && wf_r_typable(ct,h,l,a,w) && wf_r_typable(ct,h,x,b,k)
    requires Qualified(ct,vpa_mutability_tt_abstract_state(a,b),c)
    ensures wf_r_typable(ct,h,x,c,w)
  {
    base_trans(ct,h[x].rt.c,b.c,c.c);
    call_return_qualifier_typable_abstract(h[x].rt.q,k,w,a.q,b.q,c.q);
  }
  lemma call_return_qualifier_typable_readonly(q: QR, k: QR, w: QR, a: Q, b: Q, c: Q)
    requires qualifier_typable_context(k,a,w) && qualifier_typable_context(q,b,k)
    requires Sub(vpa_mutability_qq_readonly_state(a,b),c)
    ensures qualifier_typable_context(q,c,w)
  {}
  lemma wf_r_typable_call_return_readonly(ct: CT, h: Heap, l: Loc, x: Loc, w: QR, a: Ty, b: Ty, c: Ty, k: QR)
    requires r_muttype(h,l) == Some(k) && wf_r_typable(ct,h,l,a,w) && wf_r_typable(ct,h,x,b,k)
    requires Qualified(ct,vpa_mutability_tt_readonly_state(a,b),c)
    ensures wf_r_typable(ct,h,x,c,w)
  {
    base_trans(ct,h[x].rt.c,b.c,c.c);
    call_return_qualifier_typable_readonly(h[x].rt.q,k,w,a.q,b.q,c.q);
  }

  ghost function Params(a: MethodSig): SEnv { [a.recv]+a.params }
  ghost function Frame(l: Loc, vs: Values): REnv { REnv([Iot(l)]+vs) }
  lemma UnpackFrame(ct: CT, h: Heap, l: Loc, vs: Values, a: MethodSig, k: QR)
    requires wf_r_config(ct,Params(a),Frame(l,vs),h) && r_muttype(h,l) == Some(k)
    ensures wf_r_typable(ct,h,l,a.recv,k) && |vs| == |a.params|
    ensures forall i: nat :: i < |vs| ==> Typed(ct,h,vs[i],a.params[i],k)
  {
    var r := Frame(l,vs);
    var s := Params(a);
    assert Typed(ct,h,r.vars[0],s[0],k);
    forall i: nat | i < |vs| ensures Typed(ct,h,vs[i],a.params[i],k)
    { assert Typed(ct,h,r.vars[i+1],s[i+1],k); }
  }
  lemma PackFrame(ct: CT, h: Heap, l: Loc, vs: Values, a: MethodSig, k: QR)
    requires wf_class_table(ct) && wf_heap(ct,h) && wf_senv(ct,Params(a))
    requires r_muttype(h,l) == Some(k) && wf_r_typable(ct,h,l,a.recv,k) && |vs| == |a.params|
    requires forall i: nat :: i < |vs| ==> Typed(ct,h,vs[i],a.params[i],k)
    ensures wf_r_config(ct,Params(a),Frame(l,vs),h)
  {
    var r := Frame(l,vs);
    var s := Params(a);
    forall i: nat | i < |s| ensures Typed(ct,h,r.vars[i],s[i],k)
    { if i > 0 { assert Typed(ct,h,vs[i-1],a.params[i-1],k); } }
    Config(ct,s,r,h,k);
  }
  lemma override_preserves_callee_frame(ct: CT, h: Heap, l: Loc, vs: Values, c: ClassName,
                                        b: QC, a: MethodSig, p: MethodSig)
    requires wf_r_config(ct,Params(p),Frame(l,vs),h) && r_basetype(h,l) == Some(c)
    requires Base(ct,c,a.recv.c) && bound(ct,a.recv.c) == Some(b) && Base(ct,a.recv.c,p.recv.c)
    requires wf_senv(ct,Params(a)) && method_override_compatible(ct,b,a,p)
    ensures wf_r_config(ct,Params(a),Frame(l,vs),h)
  {
    var k := h[l].rt.q;
    assert wf_obj(ct,h,l);
    runtime_qualifier_agrees_with_super_bound(ct,c,a.recv.c,k,b);
    var r := Frame(l,vs);
    UnpackFrame(ct,h,l,vs,p,k);
    override_parameter_qualifier_typable(k,k,b,p.recv.q,a.recv.q);
    forall i: nat | i < |vs| ensures Typed(ct,h,vs[i],a.params[i],k)
    {
      assert Typed(ct,h,vs[i],p.params[i],k);
      assert Qualified(ct,Adapt(b,p.params[i]),a.params[i]);
      if vs[i].Iot? {
        wf_r_typable_override_parameter(ct,h,vs[i].loc,p.params[i],a.params[i],k,b);
      }
    }
    PackFrame(ct,h,l,vs,a,k);
  }
  lemma FrameChain(ct: CT, h: Heap, l: Loc, vs: Values, c: ClassName, a: MethodSig, p: MethodSig, rest: seq<MethodSig>)
    requires Chain(ct,a,p,rest) && wf_r_config(ct,Params(p),Frame(l,vs),h)
    requires r_basetype(h,l) == Some(c) && Base(ct,c,a.recv.c)
    ensures wf_r_config(ct,Params(a),Frame(l,vs),h)
    decreases |rest|
  {
    if rest != [] {
      base_trans(ct,c,a.recv.c,rest[0].recv.c);
      FrameChain(ct,h,l,vs,c,rest[0],p,rest[1..]);
      override_preserves_callee_frame(ct,h,l,vs,c,ct[a.recv.c].sig.b,a,rest[0]);
    }
  }
  lemma refinement_preserves_callee_frame(ct: CT, h: Heap, l: Loc, vs: Values, c: ClassName, a: MethodSig, p: MethodSig)
    requires Refines(ct,a,p) && wf_r_config(ct,Params(p),Frame(l,vs),h)
    requires r_basetype(h,l) == Some(c) && Base(ct,c,a.recv.c)
    ensures wf_r_config(ct,Params(a),Frame(l,vs),h)
  {
    var rest :| Chain(ct,a,p,rest);
    FrameChain(ct,h,l,vs,c,a,p,rest);
  }
  ghost predicate SuperBounds(ct: CT, c: ClassName, k: QR) {
    forall d: ClassName, b: QC :: Base(ct,c,d) && bound(ct,d) == Some(b) ==> vpa_mutability_runtime_bound_agree(k,b)
  }
  lemma ReturnChain(ct: CT, h: Heap, x: Loc, c: ClassName, k: QR, a: MethodSig, p: MethodSig, rest: seq<MethodSig>)
    requires Chain(ct,a,p,rest) && SuperBounds(ct,c,k) && Base(ct,c,a.recv.c)
    requires wf_r_typable(ct,h,x,a.ret,k)
    ensures wf_r_typable(ct,h,x,p.ret,k)
    decreases |rest|
  {
    if rest != [] {
      base_trans(ct,c,a.recv.c,rest[0].recv.c);
      var b := ct[a.recv.c].sig.b;
      assert bound(ct,a.recv.c) == Some(b);
      wf_r_typable_override_return(ct,h,x,a.ret,rest[0].ret,k,b);
      ReturnChain(ct,h,x,c,k,rest[0],p,rest[1..]);
    }
  }
  lemma refinement_preserves_return_typability(ct: CT, h: Heap, x: Loc, c: ClassName, k: QR, a: MethodSig, p: MethodSig)
    requires Refines(ct,a,p) && SuperBounds(ct,c,k) && Base(ct,c,a.recv.c)
    requires wf_r_typable(ct,h,x,a.ret,k)
    ensures wf_r_typable(ct,h,x,p.ret,k)
  {
    var rest :| Chain(ct,a,p,rest);
    ReturnChain(ct,h,x,c,k,a,p,rest);
  }
  lemma refinement_preserves_call_result_abstract(ct: CT, h: Heap, l: Loc, x: Loc, c: ClassName, k: QR, w: QR,
                                               t: Ty, u: Ty, a: MethodSig, p: MethodSig)
    requires wf_class_table(ct) && wf_heap(ct,h) && r_basetype(h,l) == Some(c) && r_muttype(h,l) == Some(k)
    requires wf_r_typable(ct,h,l,t,w) && Refines(ct,a,p) && Base(ct,c,a.recv.c)
    requires wf_r_typable(ct,h,x,a.ret,k) && Qualified(ct,vpa_mutability_tt_abstract_state(t,p.ret),u)
    ensures wf_r_typable(ct,h,x,u,w)
  {
    assert wf_obj(ct,h,l);
    forall d: ClassName, b: QC | Base(ct,c,d) && bound(ct,d) == Some(b)
      ensures vpa_mutability_runtime_bound_agree(k,b)
    { runtime_qualifier_agrees_with_super_bound(ct,c,d,k,b); }
    refinement_preserves_return_typability(ct,h,x,c,k,a,p);
    wf_r_typable_call_return_abstract(ct,h,l,x,w,t,p.ret,u,k);
  }
  lemma refinement_preserves_call_result_readonly(ct: CT, h: Heap, l: Loc, x: Loc, c: ClassName, k: QR, w: QR,
                                               t: Ty, u: Ty, a: MethodSig, p: MethodSig)
    requires wf_class_table(ct) && wf_heap(ct,h) && r_basetype(h,l) == Some(c) && r_muttype(h,l) == Some(k)
    requires wf_r_typable(ct,h,l,t,w) && Refines(ct,a,p) && Base(ct,c,a.recv.c)
    requires wf_r_typable(ct,h,x,a.ret,k) && Qualified(ct,vpa_mutability_tt_readonly_state(t,p.ret),u)
    ensures wf_r_typable(ct,h,x,u,w)
  {
    assert wf_obj(ct,h,l);
    forall d: ClassName, b: QC | Base(ct,c,d) && bound(ct,d) == Some(b)
      ensures vpa_mutability_runtime_bound_agree(k,b)
    { runtime_qualifier_agrees_with_super_bound(ct,c,d,k,b); }
    refinement_preserves_return_typability(ct,h,x,c,k,a,p);
    wf_r_typable_call_return_readonly(ct,h,l,x,w,t,p.ret,u,k);
  }
  lemma runtime_call_signature_refines(ct: CT, s: SEnv, r: REnv, h: Heap, y: Var, t: Ty, l: Loc, c: ClassName,
                                     m: MethodName, a: Method, p: Method)
    requires wf_r_config(ct,s,r,h) && static_getType(s,y) == Some(t)
    requires runtime_getVal(r,y) == Some(Iot(l)) && r_basetype(h,l) == Some(c)
    requires FindMethodWithName(ct,c,m,a) && FindMethodWithName(ct,t.c,m,p)
    ensures Refines(ct,a.sig,p.sig)
  {
    runtime_value_base_subtype(ct,s,r,h,y,t,l,c);
    method_signature_refines_subtype(ct,c,t.c,m,a,p);
  }
  lemma runtime_call_scope_eq(ct: CT, s: SEnv, r: REnv, h: Heap, y: Var, t: Ty, l: Loc, c: ClassName,
                                     m: MethodName, a: Method, p: Method)
    requires wf_r_config(ct,s,r,h) && static_getType(s,y) == Some(t)
    requires runtime_getVal(r,y) == Some(Iot(l)) && r_basetype(h,l) == Some(c)
    requires FindMethodWithName(ct,c,m,a) && FindMethodWithName(ct,t.c,m,p)
    ensures a.sig.scope == p.sig.scope
  {
    runtime_value_base_subtype(ct,s,r,h,y,t,l,c);
    method_signature_refines_subtype(ct,c,t.c,m,a,p);
    method_signature_refinement_scope_eq(ct,a.sig,p.sig);
  }
  lemma eval_stmt_preserves_receiver_addr_eq_loc(ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap,
                                                st: Stmt, t: SEnv, u: REnv, g: Heap, l: Loc, j: Loc)
    requires wf_r_config(ct,s,r,h) && stmt_typing(ct,s,mt,st,t) && eval_stmt(ct,r,h,st,OK,u,g)
    requires get_this_var_mapping(r.vars) == Some(l) && get_this_var_mapping(u.vars) == Some(j)
    ensures l == j
  { eval_stmt_preserves_receiver_addr_mapping_eq(ct,s,mt,r,h,st,t,u,g); }
}
