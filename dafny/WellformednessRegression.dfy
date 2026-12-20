module WellformednessRegression {
  import opened Syntax
  import opened Helpers
  import opened Pico
  import opened Typing
  import opened Bigstep
  import opened Subtyping
  import opened ViewpointAdaptation
  import opened Properties

  function Witness(): Class {
    Class(ClassSig(RDM_c,0,None),ClassBody([],Ctor(CtorSig(RDM_c,[])),[]))
  }
  function Table(): CT { [Witness()] }
  lemma witness_class_table_well_formed()
    ensures wf_class_table(Table())
  {
    var ct := Table();
    assert FieldsAt(ct,0,0) == Some([]);
    assert CollectFields(ct,0,[]);
    assert wf_constructor_object(ct,0,Witness().body.ctor);
    assert UniqueNames([]);
    assert wf_class(ct,Witness());
  }
  lemma readonly_field_with_mutable_bound_is_well_formed()
    ensures wf_field([Witness(),Class(ClassSig(Mut_c,1,Some(0)),Witness().body)],Field(FieldType(Final,RO_f,1),0))
  {}
  function Touch(q: Q): MethodSig { MethodSig(AbstractState,Ty(RO,0),0,Ty(q,0),[]) }
  lemma mutable_bound_allows_mutable_receiver_override()
    ensures method_override_compatible(Table(),Mut_c,Touch(Mut),Touch(RDM))
  {
    base_refl(Table(),0);
    assert Qualified(Table(),Ty(RO,0),Adapt(Mut_c,Ty(RO,0)));
  }
  lemma behavioral_return_and_parameter_variance()
    ensures method_override_compatible(Table(),Mut_c,
      MethodSig(AbstractState,Ty(Imm,0),1,Ty(Mut,0),[Ty(RO,0)]),
      MethodSig(AbstractState,Ty(RO,0),1,Ty(RDM,0),[Ty(Imm,0)]))
  {
    base_refl(Table(),0);
    assert Qualified(Table(),Ty(Imm,0),Adapt(Mut_c,Ty(RO,0)));
    assert Qualified(Table(),Adapt(Mut_c,Ty(Imm,0)),Ty(RO,0));
  }
  lemma mutable_bound_allows_mutable_return_through_rdm_contract()
    ensures method_override_compatible(Table(),Mut_c,
      MethodSig(ReadonlyState,Ty(Mut,0),2,Ty(RO,0),[]),MethodSig(ReadonlyState,Ty(RDM,0),2,Ty(RDM,0),[]))
  {
    base_refl(Table(),0);
    assert Qualified(Table(),Ty(Mut,0),Adapt(Mut_c,Ty(RDM,0)));
  }
  lemma rdm_bound_rejects_mutable_receiver_override()
    ensures !method_override_compatible(Table(),RDM_c,Touch(Mut),Touch(RDM))
  { assert !Sub(Adapt(RDM_c,Touch(RDM).recv).q,Touch(Mut).recv.q); }
  function Slot(): Field { Field(FieldType(RDA,RDM_f,0),0) }
  function Signature(): CtorSig { CtorSig(Imm_c,[Ty(RDM,0)]) }
  function Constructors(): CT {
    [Witness(),Class(ClassSig(Imm_c,1,Some(0)),ClassBody([Slot()],Ctor(Signature()),[]))]
  }
  lemma rdm_constructor_parameter_is_adapted_with_immutable_field()
    ensures wf_constructor(Constructors(),1,Signature())
  {
    var ct := Constructors();
    var cs := Signature();
    assert FieldsAt(ct,0,0) == Some([]);
    assert CollectFields(ct,0,[]);
    FieldsInherit(ct,1,0,[]);
    assert ct[1].body.fields == [Slot()];
    assert []+ct[1].body.fields == [Slot()];
    assert CollectFields(ct,1,[Slot()]);
    base_refl(ct,0);
    assert Qualified(ct,Adapt(Imm_c,Ty(RDM,0)),Ty(vpa_mutability_constructor_fld(Imm_c,RDM_f),0));
    assert Forall2((t: Ty, fd: Field) => Qualified(ct,Adapt(cs.b,t),
        Ty(vpa_mutability_constructor_fld(cs.b,fd.ft.q),fd.ft.c)),cs.params,[Slot()]);
  }
  lemma witness_runtime_configuration_well_formed()
    ensures wf_r_config(Table(),[Ty(RDM,0)],REnv([Iot(0)]),[Obj(RT(Mut_r,0),[])])
  {
    var h := [Obj(RT(Mut_r,0),[])];
    var ct := Table();
    witness_class_table_well_formed();
    assert FieldsAt(ct,0,0) == Some([]);
    assert CollectFields(ct,0,[]);
    BuildObject(ct,h,0,[]);
    base_refl(ct,0);
    assert wf_stypeuse(ct,RDM,0);
    assert wf_r_typable(ct,h,0,Ty(RDM,0),Mut_r);
    Config(ct,[Ty(RDM,0)],REnv([Iot(0)]),h,Mut_r);
  }
}
