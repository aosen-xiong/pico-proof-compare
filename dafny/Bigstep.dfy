module Bigstep {
  import opened Syntax
  import opened Helpers
  import opened Pico
  import opened Typing
  import opened Reachability
  import opened Subtyping
  import opened ViewpointAdaptation

  ghost function get_this_var_mapping(v: Values): Opt<Loc> {
    if v != [] && v[0].Iot? then Some(v[0].loc) else None
  }
  lemma get_this_var_mapping_app_null_last(v: Values)
    ensures get_this_var_mapping(v+[Null_a]) == get_this_var_mapping(v)
  {}
  lemma get_this_var_mapping_update_vars_app_null(r: REnv)
    ensures get_this_var_mapping(SetVars(r,r.vars+[Null_a]).vars) == get_this_var_mapping(r.vars)
  {}
  ghost function r_muttype(h: Heap, x: Loc): Opt<QR> {
    if x < |h| then Some(h[x].rt.q) else None
  }
  ghost function r_basetype(h: Heap, x: Loc): Opt<ClassName> {
    if x < |h| then Some(h[x].rt.c) else None
  }
  ghost function r_type(h: Heap, x: Loc): Opt<RT> {
    if x < |h| then Some(h[x].rt) else None
  }
  ghost function update_field(h: Heap, x: Loc, f: Var, v: Value): Heap {
    if x < |h| then h[x := SetFields(h[x],update(f,v,h[x].fields))] else h
  }
  lemma update_field_length(h: Heap, x: Loc, f: Var, v: Value)
    ensures |update_field(h,x,f,v)| == |h|
  {}
  predicate vpa_mutability_runtime_bound_agree(q: QR, b: QC) {
    b == RDM_c || (q == Mut_r && b == Mut_c) || (q == Imm_r && b == Imm_c)
  }
  ghost predicate wf_rtypeuse(ct: CT, q: QR, c: ClassName) {
    c < |ct| && vpa_mutability_runtime_bound_agree(q,ct[c].sig.b)
  }
  predicate qualifier_typable_heap(q: QR, s: Q) {
    s == RO || s == (if q == Mut_r then Mut else Imm)
  }
  predicate qualifier_typable_context(q: QR, s: Q, k: QR) {
    var a := vpa_mutability_runtime(k,s);
    a == Lost || qualifier_typable_heap(q,a)
  }
  ghost predicate FieldOK(ct: CT, h: Heap, k: QR, v: Value, fd: Field) {
    v.Null_a? || (v.loc < |h| && Base(ct,h[v.loc].rt.c,fd.ft.c) &&
      qualifier_typable_heap(h[v.loc].rt.q,vpa_mutability_rec_fld(k,fd.ft.q)))
  }
  ghost predicate wf_obj(ct: CT, h: Heap, x: Loc) {
    x < |h| && wf_rtypeuse(ct,h[x].rt.q,h[x].rt.c) &&
    exists fs :: CollectFields(ct,h[x].rt.c,fs) &&
      Forall2((v: Value, fd: Field) => FieldOK(ct,h,h[x].rt.q,v,fd),h[x].fields,fs)
  }
  ghost predicate wf_renv(ct: CT, r: REnv, h: Heap) {
    r.vars != [] && r.vars[0].Iot? && r.vars[0].loc < |h| &&
    Forall((v: Value) => v.Null_a? || v.loc < |h|,r.vars)
  }
  ghost predicate wf_heap(ct: CT, h: Heap) {
    forall x: Loc :: x < |h| ==> wf_obj(ct,h,x)
  }
  ghost predicate wf_r_typable(ct: CT, h: Heap, x: Loc, t: Ty, k: QR) {
    x < |h| && Base(ct,h[x].rt.c,t.c) && qualifier_typable_context(h[x].rt.q,t.q,k)
  }
  ghost predicate Typed(ct: CT, h: Heap, v: Value, t: Ty, k: QR) {
    v.Null_a? || wf_r_typable(ct,h,v.loc,t,k)
  }
  ghost predicate wf_r_config(ct: CT, s: SEnv, r: REnv, h: Heap) {
    wf_class_table(ct) && wf_heap(ct,h) && wf_renv(ct,r,h) && wf_senv(ct,s) &&
    |s| == |r.vars| &&
    forall i: nat :: i < |s| ==> Typed(ct,h,r.vars[i],s[i],h[r.vars[0].loc].rt.q)
  }
  datatype Result = OK | MUTATIONEXP | NPE
  function runtime_vpa_assignability(q: QR, a: A): A {
    if a == Assignable || (q == Mut_r && a == RDA) then Assignable else Final
  }
  ghost predicate reachable_locations_from_initial_env(h: Heap, r: REnv, y: Loc) {
    exists x: Loc :: Iot(x) in r.vars && reachable(h,x,y)
  }
  ghost function Read(r: REnv, h: Heap, e: Expr): Opt<(Value,Result)> {
    match e
    case ENull => Some((Null_a,OK))
    case EVar(x) => if x < |r.vars| then Some((r.vars[x],OK)) else None
    case EField(x,f) =>
      if x >= |r.vars| then None
      else if r.vars[x].Null_a? then Some((Null_a,NPE))
      else var l := r.vars[x].loc;
           if l < |h| && f < |h[l].fields| then Some((h[l].fields[f],OK)) else None
  }
  ghost predicate eval_expr(ct: CT, r: REnv, h: Heap, e: Expr, v: Value, a: Result, u: REnv, g: Heap) {
    Read(r,h,e) == Some((v,a)) && r == u && h == g
  }
  lemma eval_expr_deterministic(ct: CT, r: REnv, h: Heap, e: Expr, v: Value, a: Result, u: REnv, g: Heap,
                               w: Value, b: Result, t: REnv, j: Heap)
    requires eval_expr(ct,r,h,e,v,a,u,g) && eval_expr(ct,r,h,e,w,b,t,j)
    ensures v == w && a == b && u == t && g == j
  {}

  datatype Outcome = Out(tag: Result, env: REnv, heap: Heap)
  datatype Tree = Leaf | Call(md: Method, body: Tree, endState: Outcome)
                | Pair(left: Tree, mid: Outcome, right: Tree)

  ghost predicate Write(ct: CT, r: REnv, h: Heap, x: Var, f: Var, y: Var, o: Outcome) {
    x < |r.vars| &&
    if r.vars[x].Null_a? then o == Out(NPE,r,h)
    else var l := r.vars[x].loc;
      l < |h| && f < |h[l].fields| && y < |r.vars| &&
      exists a :: sf_assignability_rel(ct,h[l].rt.c,f,a) &&
        o == (if runtime_vpa_assignability(h[l].rt.q,a) == Assignable
              then Out(OK,r,update_field(h,l,f,r.vars[y])) else Out(MUTATIONEXP,r,h))
  }
  ghost predicate Invoke(ct: CT, r: REnv, h: Heap, y: Var, m: MethodName, zs: seq<Var>, md: Method) {
    y < |r.vars| && r.vars[y].Iot? && r.vars[y].loc < |h| &&
    FindMethodWithName(ct,h[r.vars[y].loc].rt.c,m,md) && runtime_lookup_list(r,zs).Some?
  }
  ghost predicate Return(r: REnv, x: Var, md: Method, b: Outcome, o: Outcome) {
    if b.tag != OK then o == b else
      md.body.result < |b.env.vars| &&
      o == Out(OK,update_r_env_value(r,x,b.env.vars[md.body.result]),b.heap)
  }
  ghost predicate Run(ct: CT, r: REnv, h: Heap, st: Stmt, d: Tree, o: Outcome)
    decreases d
  {
    match st
    case SSkip => o == Out(OK,r,h)
    case SLocal(_,x) => x >= |r.vars| && o == Out(OK,REnv(r.vars+[Null_a]),h)
    case SVarAss(x,e) =>
      var a := Read(r,h,e);
      x < |r.vars| && a.Some? &&
      (if a.item.1 == OK then o == Out(OK,update_r_env_value(r,x,a.item.0),h)
       else a.item.1 == NPE && o == Out(NPE,r,h))
    case SFldWrite(x,f,y) => Write(ct,r,h,x,f,y,o)
    case SNew(x,b,c,zs) =>
      var args := runtime_lookup_list(r,zs);
      r.vars != [] && r.vars[0].Iot? && r.vars[0].loc < |h| && args.Some? &&
      o == Out(OK,update_r_env_value(r,x,Iot(|h|)),
        h+[Obj(RT(vpa_mutability_object_creation(h[r.vars[0].loc].rt.q,b),c),args.item)])
    case SCall(x,m,y,zs) =>
      y < |r.vars| &&
      (if r.vars[y].Null_a? then o == Out(NPE,r,h)
       else (d.Call? && Invoke(ct,r,h,y,m,zs,d.md) &&
         Run(ct,REnv([r.vars[y]]+runtime_lookup_list(r,zs).item),h,d.md.body.code,d.body,d.endState) &&
         Return(r,x,d.md,d.endState,o)))
    case SSeq(a,b) =>
      d.Pair? && Run(ct,r,h,a,d.left,d.mid) &&
      (if d.mid.tag != OK then o == d.mid else Run(ct,d.mid.env,d.mid.heap,b,d.right,o))
  }
  ghost predicate eval_stmt(ct: CT, r: REnv, h: Heap, st: Stmt, a: Result, u: REnv, g: Heap) {
    exists d :: Run(ct,r,h,st,d,Out(a,u,g))
  }
  lemma WriteUnique(ct: CT, r: REnv, h: Heap, x: Var, f: Var, y: Var, o: Outcome, p: Outcome)
    requires Write(ct,r,h,x,f,y,o) && Write(ct,r,h,x,f,y,p)
    ensures o == p
  {
    if r.vars[x].Iot? {
      var l := r.vars[x].loc;
      forall a,b | sf_assignability_rel(ct,h[l].rt.c,f,a) && sf_assignability_rel(ct,h[l].rt.c,f,b)
        ensures a == b
      { sf_assignability_deterministic_rel(ct,h[l].rt.c,f,a,b); }
    }
  }
  lemma RunUnique(ct: CT, r: REnv, h: Heap, st: Stmt, d: Tree, o: Outcome, e: Tree, p: Outcome)
    requires Run(ct,r,h,st,d,o) && Run(ct,r,h,st,e,p)
    ensures o == p
    decreases d
  {
    match st
    case SFldWrite(x,f,y) => WriteUnique(ct,r,h,x,f,y,o,p);
    case SCall(x,m,y,zs) =>
      if r.vars[y].Iot? {
        find_method_with_name_deterministic(ct,h[r.vars[y].loc].rt.c,m,d.md,e.md);
        RunUnique(ct,REnv([r.vars[y]]+runtime_lookup_list(r,zs).item),h,d.md.body.code,
                  d.body,d.endState,e.body,e.endState);
      }
    case SSeq(a,b) =>
      RunUnique(ct,r,h,a,d.left,d.mid,e.left,e.mid);
      if d.mid.tag == OK { RunUnique(ct,d.mid.env,d.mid.heap,b,d.right,o,e.right,p); }
    case _ =>
  }
  lemma eval_stmt_deterministic(ct: CT, r: REnv, h: Heap, st: Stmt, a: Result, u: REnv, g: Heap,
                               b: Result, v: REnv, j: Heap)
    requires eval_stmt(ct,r,h,st,a,u,g) && eval_stmt(ct,r,h,st,b,v,j)
    ensures a == b && u == v && g == j
  {
    var d :| Run(ct,r,h,st,d,Out(a,u,g));
    var e :| Run(ct,r,h,st,e,Out(b,v,j));
    RunUnique(ct,r,h,st,d,Out(a,u,g),e,Out(b,v,j));
  }

  lemma qualifier_typable_subtype(ct: CT, q: QR, a: Ty, b: Ty, k: QR)
    requires Qualified(ct,a,b) && qualifier_typable_context(q,a.q,k)
    ensures qualifier_typable_context(q,b.q,k)
  {}
  lemma wf_r_typable_subtype(ct: CT, h: Heap, l: Loc, a: Ty, b: Ty, k: QR)
    requires wf_heap(ct,h) && wf_r_typable(ct,h,l,a,k) && Qualified(ct,a,b)
    ensures wf_r_typable(ct,h,l,b,k)
  {
    qualifier_typable_subtype(ct,h[l].rt.q,a,b,k);
    base_trans(ct,h[l].rt.c,a.c,b.c);
  }
  ghost function get_this_qualified_type(s: SEnv): Opt<Ty> {
    if s == [] then None else Some(s[0])
  }
  lemma get_this_qualified_type_nth_error(s: SEnv, t: Ty)
    requires get_this_qualified_type(s) == Some(t)
    ensures gget(s,0) == Some(t)
  {}
  lemma get_this_var_mapping_runtime_getVal(r: REnv, l: Loc)
    requires get_this_var_mapping(r.vars) == Some(l)
    ensures runtime_getVal(r,0) == Some(Iot(l))
  {}
  lemma vpa_mutability_tt_sctype_abstract_state(a: Ty, b: Ty)
    ensures vpa_mutability_tt_abstract_state(a,b).c == b.c
  {}
  lemma vpa_mutability_tt_sctype_readonly_state(a: Ty, b: Ty)
    ensures vpa_mutability_tt_readonly_state(a,b).c == b.c
  {}
  lemma Forall2_nth_error_prop<T,U>(p: (T,U) -> bool, xs: seq<T>, ys: seq<U>, i: nat, x: T, y: U)
    requires Forall2(p,xs,ys) && gget(xs,i) == Some(x) && gget(ys,i) == Some(y)
    ensures p(x,y)
  { assert p(xs[i],ys[i]); }
  lemma nth_error_update_neq<T>(xs: seq<T>, i: nat, j: nat, v: T)
    requires i != j
    ensures gget(update(i,v,xs),j) == gget(xs,j)
  {}
  lemma runtime_lookup_list_preserves_length(r: REnv, zs: seq<Var>, vs: Values)
    requires runtime_lookup_list(r,zs) == Some(vs)
    ensures |zs| == |vs|
  {}
  lemma LookupAt<T,U>(f: T -> Opt<U>, xs: seq<T>, ys: seq<U>, i: nat)
    requires mapM(f,xs) == Some(ys) && i < |xs|
    ensures f(xs[i]) == Some(ys[i])
  { assert f(xs[i]).Some?; }
  lemma runtime_lookup_list_preserves_typing(ct: CT, s: SEnv, r: REnv, h: Heap, zs: seq<Var>,
                                            vs: Values, ts: SEnv, l: Loc, k: QR)
    requires get_this_var_mapping(r.vars) == Some(l) && r_muttype(h,l) == Some(k)
    requires wf_r_config(ct,s,r,h) && static_getType_list(s,zs) == Some(ts)
    requires runtime_lookup_list(r,zs) == Some(vs)
    ensures Forall2((v: Value, t: Ty) => Typed(ct,h,v,t,k),vs,ts)
  {
    runtime_lookup_list_preserves_length(r,zs,vs);
    static_getType_list_preserves_length(s,zs,ts);
    forall i | 0 <= i < |vs| ensures Typed(ct,h,vs[i],ts[i],k)
    {
      LookupAt((j: Loc) => runtime_getVal(r,j),zs,vs,i);
      LookupAt((j: Loc) => static_getType(s,j),zs,ts,i);
      assert Typed(ct,h,r.vars[zs[i]],s[zs[i]],k);
    }
  }
  lemma heap_extension_preserves_objects(h: Heap, o: Obj, l: Loc)
    requires l < |h|
    ensures runtime_getObj(h+[o],l) == runtime_getObj(h,l)
  {}
  lemma Forall2_length<T,U>(p: (T,U) -> bool, xs: seq<T>, ys: seq<U>)
    requires Forall2(p,xs,ys)
    ensures |xs| == |ys|
  {}
  lemma runtime_lookup_list_preserves_wf_values(ct: CT, r: REnv, h: Heap, zs: seq<Var>, vs: Values)
    requires wf_renv(ct,r,h) && runtime_lookup_list(r,zs) == Some(vs)
    ensures Forall((v: Value) => v.Null_a? || v.loc < |h|,vs)
  {
    runtime_lookup_list_preserves_length(r,zs,vs);
    forall v | v in vs ensures v.Null_a? || v.loc < |h|
    {
      var i :| 0 <= i < |vs| && vs[i] == v;
      LookupAt((j: Loc) => runtime_getVal(r,j),zs,vs,i);
      assert v in r.vars;
    }
  }

  ghost predicate Extends(h: Heap, g: Heap) {
    |h| <= |g| && forall i: nat :: i < |h| ==> g[i].rt == h[i].rt
  }
  lemma FieldExtends(h: Heap, l: Loc, f: Var, v: Value)
    ensures Extends(h,update_field(h,l,f,v))
  {
    forall i: nat | i < |h| ensures update_field(h,l,f,v)[i].rt == h[i].rt
    { if i == l {} }
  }
  lemma WriteExtends(ct: CT, r: REnv, h: Heap, x: Var, f: Var, y: Var, o: Outcome)
    requires Write(ct,r,h,x,f,y,o)
    ensures Extends(h,o.heap)
  {
    if r.vars[x].Iot? { FieldExtends(h,r.vars[x].loc,f,r.vars[y]); }
  }
  lemma RunExtends(ct: CT, r: REnv, h: Heap, st: Stmt, d: Tree, o: Outcome)
    requires Run(ct,r,h,st,d,o)
    ensures Extends(h,o.heap)
    decreases d
  {
    match st
    case SFldWrite(x,f,y) => WriteExtends(ct,r,h,x,f,y,o);
    case SCall(x,m,y,zs) =>
      if r.vars[y].Iot? {
        RunExtends(ct,REnv([r.vars[y]]+runtime_lookup_list(r,zs).item),h,d.md.body.code,d.body,d.endState);
      }
    case SSeq(a,b) =>
      RunExtends(ct,r,h,a,d.left,d.mid);
      if d.mid.tag == OK {
        RunExtends(ct,d.mid.env,d.mid.heap,b,d.right,o);
        forall i: nat | i < |h| ensures h[i].rt == o.heap[i].rt
        { assert h[i].rt == d.mid.heap[i].rt; }
      }
    case _ =>
  }
  lemma runtime_preserves_r_type_heap(ct: CT, r: REnv, h: Heap, l: Loc, t: RT, g: Heap,
                                     vs: Values, st: Stmt, u: REnv)
    requires runtime_getObj(h,l) == Some(Obj(t,vs)) && eval_stmt(ct,r,h,st,OK,u,g)
    ensures exists ws :: runtime_getObj(g,l) == Some(Obj(t,ws))
  {
    var d :| Run(ct,r,h,st,d,Out(OK,u,g));
    RunExtends(ct,r,h,st,d,Out(OK,u,g));
    assert g[l].rt == t;
    assert g[l] == Obj(t,g[l].fields);
  }
  lemma FieldRead(ct: CT, h: Heap, l: Loc, f: Var, fd: Field, t: Ty, k: QR, mt: Scope)
    requires wf_heap(ct,h) && wf_r_typable(ct,h,l,t,k) && FieldLookup(ct,t.c,f,fd)
    ensures l < |h| && f < |h[l].fields| && Typed(ct,h,h[l].fields[f],FieldView(mt,t.q,fd),k)
  {
    assert wf_obj(ct,h,l);
    var o := h[l];
    var fs :| CollectFields(ct,o.rt.c,fs) &&
      Forall2((v: Value, a: Field) => FieldOK(ct,h,o.rt.q,v,a),o.fields,fs);
    field_inheritance_subtyping(ct,o.rt.c,t.c,f,fd);
    var gs :| CollectFields(ct,o.rt.c,gs) && gget(gs,f) == Some(fd);
    collect_fields_deterministic_rel(ct,o.rt.c,fs,gs);
    assert FieldOK(ct,h,o.rt.q,o.fields[f],fs[f]);
    if o.fields[f].Iot? {
      var q := h[o.fields[f].loc].rt.q;
      assert qualifier_typable_heap(q,vpa_mutability_rec_fld(o.rt.q,fd.ft.q));
      assert qualifier_typable_context(q,FieldView(mt,t.q,fd).q,k);
    }
  }
  lemma expr_eval_preservation(ct: CT, s: SEnv, mt: Scope, r: REnv, h: Heap, e: Expr, v: Value,
                              u: REnv, g: Heap, t: Ty, l: Loc, k: QR)
    requires get_this_var_mapping(r.vars) == Some(l) && r_muttype(h,l) == Some(k)
    requires wf_r_config(ct,s,r,h) && expr_has_type(ct,s,mt,e,t) && eval_expr(ct,r,h,e,v,OK,u,g)
    ensures Typed(ct,h,v,t,k)
  {
    match e
    case ENull =>
    case EVar(x) => assert Typed(ct,h,r.vars[x],s[x],k);
    case EField(x,f) =>
      var fd :| FieldLookup(ct,s[x].c,f,fd) && t == FieldView(mt,s[x].q,fd);
      assert Typed(ct,h,r.vars[x],s[x],k);
      FieldRead(ct,h,r.vars[x].loc,f,fd,s[x],k,mt);
  }
}
