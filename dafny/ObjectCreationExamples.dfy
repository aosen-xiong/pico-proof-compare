module ObjectCreationExamples {
  import opened Syntax
  import opened Helpers
  import opened Pico
  import opened Typing
  import opened Bigstep
  import opened Subtyping
  import opened ViewpointAdaptation
  ghost function Example(): CT {
    [Class(ClassSig(RDM_c,0,None),ClassBody([],Ctor(CtorSig(RDM_c,[Ty(RDM,0)])),[]))]
  }
  ghost function Vars(q: Q): SEnv { [Ty(RDM,0),Ty(q,0),Ty(RO,0)] }
  lemma Instantiate(b: QC)
    ensures stmt_typing(Example(),Vars(Qc(b)),ReadonlyState,SNew(2,b,0,[1]),Vars(Qc(b)))
  {
    var ct := Example();
    var s := Vars(Qc(b));
    var cs := CtorSig(RDM_c,[Ty(RDM,0)]);
    var ts := [Ty(Qc(b),0)];
    base_refl(ct,0);
    assert wf_senv(ct,s);
    assert static_getType(s,1) == Some(ts[0]);
    var zs: seq<Var> := [1];
    var fn := (i: Var) => static_getType(s,i);
    assert forall i :: 0 <= i < |zs| ==> fn(zs[i]).Some?;
    assert mapM(fn,zs).Some?;
    LookupAt(fn,zs,mapM(fn,zs).item,0);
    assert mapM(fn,zs).item == ts;
    assert static_getType_list(s,[1]) == Some(ts);
    assert constructor_sig_lookup(ct,0) == Some(cs);
    assert Adapt(b,cs.params[0]) == ts[0];
    assert Qualified(ct,ts[0],Adapt(b,cs.params[0]));
    assert Forall2((a: Ty, u: Ty) => Qualified(ct,a,Adapt(b,u)),ts,cs.params);
    assert Qualified(ct,Ty(Qc(b),0),s[2]);
  }
  lemma object_creation_rdm_constructor_rdm_instantiation()
    ensures stmt_typing(Example(),Vars(RDM),ReadonlyState,SNew(2,RDM_c,0,[1]),Vars(RDM))
  { Instantiate(RDM_c); }
  lemma object_creation_rdm_constructor_imm_instantiation()
    ensures stmt_typing(Example(),Vars(Imm),ReadonlyState,SNew(2,Imm_c,0,[1]),Vars(Imm))
  { Instantiate(Imm_c); }
  lemma object_creation_rdm_constructor_mut_instantiation()
    ensures stmt_typing(Example(),Vars(Mut),ReadonlyState,SNew(2,Mut_c,0,[1]),Vars(Mut))
  { Instantiate(Mut_c); }
}
