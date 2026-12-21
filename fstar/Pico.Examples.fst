module Pico.Examples
open Pico.Syntax
open Pico.Helpers
open Pico.Subtyping
open Pico.ViewpointAdaptation
open Pico.Lookup
open Pico.Typing
open Pico.Refinement
open FStar.List.Tot
open Pico.Runtime
open Pico.Bigstep

let ty (a:q) = {sqtype=a;sctype=0}
let ctor (b:q_c) (ps:s_env) = {cqualifier=b;cparams=ps}
let cls (b:q_c) (n:nat) (sup:option nat) (fs:list field_def) (k:constructor_sig) =
 {signature={class_qualifier=b;cname=n;super=sup};body={fields=fs;constructor={csignature=k};methods=[]}}
let witness = cls RDM_c 0 None [] (ctor RDM_c [])
let wt = [witness]
let witness_class_table_well_formed () : Tot (wf_class_table wt) =
 Mkwf_class_table #wt witness () (fun i d -> ObjectClass () (Root 0 witness))
let ex = [cls RDM_c 0 None [] (ctor RDM_c [ty RDM])]
let gamma (b:q_c) = [ty RDM;ty (bound_q b);ty RO]
let creation (b:q_c) = stmt_typing ex ReadonlyState (gamma b) (SNew 2 b 0 [1]) (gamma b)
let create (b:q_c) : Tot (creation b) =
 let a = ty (bound_q b) in
 assert_norm (wf_senv ex (gamma b));
 TNew #ex #ReadonlyState (gamma b) 2 (ty RO) [1] [a] (ty RDM) b 0 (ctor RDM_c [ty RDM])
   (PCons (QRefl a) PNil) (QSub a (ty RO) (BaseRefl 0))
let object_creation_rdm_constructor_rdm_instantiation () : Tot (creation RDM_c) = create RDM_c
let object_creation_rdm_constructor_imm_instantiation () : Tot (creation Imm_c) = create Imm_c
let object_creation_rdm_constructor_mut_instantiation () : Tot (creation Mut_c) = create Mut_c
let fld (k:assignability) (d:q_f) (c:nat) = {ftype={fassign=k;mutability=d;f_base_type=c};fname=0}
let readonly_field_with_mutable_bound_is_well_formed () :
 Lemma (wf_field [witness;cls Mut_c 1 (Some 0) [] (ctor RDM_c [])] (fld Final RO_f 1)) = ()
let sig0 (s:method_scope) (ret:q) (n:nat) (r:q) (xs:s_env) =
 {mscope=s;mret=ty ret;mname=n;mreceiver=ty r;mparams=xs}
let left0 = sig0 AbstractState RO 0 Mut []
let right0 = sig0 AbstractState RO 0 RDM []
let mutable_bound_allows_mutable_receiver_override () : Tot (compatible wt Mut_c left0 right0) =
 Mkcompatible #wt #Mut_c #left0 #right0 () (QRefl (ty RO)) PNil
let rdm_bound_rejects_mutable_receiver_override (u:compatible wt RDM_c left0 right0) : Lemma False =
 let _ = u.signature_ok in ()
let left1 = sig0 AbstractState Imm 1 Mut [ty RO]
let right1 = sig0 AbstractState RO 1 RDM [ty Imm]
let behavioral_return_and_parameter_variance () : Tot (compatible wt Mut_c left1 right1) =
 let sub = QSub #wt (ty Imm) (ty RO) (BaseRefl 0) in
 Mkcompatible #wt #Mut_c #left1 #right1 () sub (PCons sub PNil)
let left2 = sig0 ReadonlyState Mut 2 RO []
let right2 = sig0 ReadonlyState RDM 2 RDM []
let mutable_bound_allows_mutable_return_through_rdm_contract () : Tot (compatible wt Mut_c left2 right2) =
 Mkcompatible #wt #Mut_c #left2 #right2 () (QRefl (ty Mut)) PNil
let field0 = fld RDA RDM_f 0
let k0 = ctor Imm_c [ty RDM]
let child = cls Imm_c 1 (Some 0) [field0] k0
let rdm_constructor_parameter_is_adapted_with_immutable_field () : Tot (wf_constructor [witness;child] 1 k0) =
 Mkwf_constructor #[witness;child] #1 #k0 () [field0] (Inherit 1 child 0 [] (Root 0 witness))
   (PCons (QRefl (ty Imm)) PNil)
let obj0 = {rt_type={rqtype=Mut_r;rctype=0};fields_map=[]}
let witness_runtime_configuration_well_formed () : Tot (config wt [ty RDM] (frame 0 []) [obj0]) =
 Mkconfig #wt #[ty RDM] #(frame 0 []) #[obj0] (witness_class_table_well_formed ())
   (fun i -> Mkwf_obj #wt #[obj0] #i obj0 [] (Root 0 witness) PNil)
   () (fun i k -> PCons (RefVal 0 (ty RDM) {actual=obj0.rt_type;base=BaseRefl 0}) PNil)
