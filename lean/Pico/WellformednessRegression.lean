import Pico.Properties

namespace Pico
open q q_c method_scope

def witness_type : qualified_type := ⟨RDM, 0⟩
def witness_constructor : constructor_def := ⟨⟨RDM_c, []⟩⟩
def witness_class : class_def := ⟨⟨RDM_c, 0, none⟩, ⟨[], witness_constructor, []⟩⟩
def witness_CT : class_table := [witness_class]

theorem witness_class_table_well_formed : wf_class_table witness_CT := by
  refine ⟨?_, ⟨witness_class, rfl, rfl⟩, ?_, ?_⟩
  · intro d mem
    simp [witness_CT] at mem
    subst d
    exact .root rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, .root rfl rfl⟩
      (by simp [Forall, witness_class]) (by simp [uniqueNames, witness_class])
  · intro i d hi get
    have dom : i < 1 := find_class_dom get
    omega
  · intro i d get
    have dom : i < 1 := find_class_dom get
    have : i = 0 := by omega
    subst i
    cases Option.some.inj (show some witness_class = some d from get)
    rfl

def mut_bound_class : class_def := ⟨⟨Mut_c, 1, some 0⟩, ⟨[], witness_constructor, []⟩⟩
def field_rule_CT : class_table := [witness_class, mut_bound_class]
def readonly_mut_bound_field : field_def := ⟨⟨.Final, .RO_f, 1⟩, 0⟩

theorem readonly_field_with_mutable_bound_is_well_formed :
    wf_field field_rule_CT readonly_mut_bound_field := ⟨.rd, by decide⟩

def base_touch_signature : method_sig := ⟨AbstractState, ⟨RO, 0⟩, 0, ⟨RDM, 0⟩, []⟩
def mutable_touch_signature : method_sig := ⟨AbstractState, ⟨RO, 0⟩, 0, ⟨Mut, 0⟩, []⟩

theorem mutable_bound_allows_mutable_receiver_override :
    method_override_compatible witness_CT Mut_c mutable_touch_signature base_touch_signature :=
  ⟨rfl, rfl, .refl (by decide) (by decide), .nil, .refl (by decide)⟩

def behavioral_base_signature : method_sig := ⟨AbstractState, ⟨RO, 0⟩, 1, ⟨RDM, 0⟩, [⟨Imm, 0⟩]⟩
def behavioral_override_signature : method_sig := ⟨AbstractState, ⟨Imm, 0⟩, 1, ⟨Mut, 0⟩, [⟨RO, 0⟩]⟩

theorem behavioral_return_and_parameter_variance :
    method_override_compatible witness_CT Mut_c behavioral_override_signature behavioral_base_signature :=
  ⟨rfl, rfl, .sub (by decide) (by decide) .rd (.refl (by decide)),
    .cons (.sub (by decide) (by decide) .rd (.refl (by decide))) .nil, .refl (by decide)⟩

def flexible_return_base_signature : method_sig := ⟨ReadonlyState, ⟨RDM, 0⟩, 2, ⟨RDM, 0⟩, []⟩
def flexible_return_override_signature : method_sig := ⟨ReadonlyState, ⟨Mut, 0⟩, 2, ⟨RO, 0⟩, []⟩

theorem mutable_bound_allows_mutable_return_through_rdm_contract :
    method_override_compatible witness_CT Mut_c
      flexible_return_override_signature flexible_return_base_signature :=
  ⟨rfl, rfl, .refl (by decide) (by decide), .nil, .rd⟩

theorem rdm_bound_rejects_mutable_receiver_override :
    ¬ method_override_compatible witness_CT RDM_c mutable_touch_signature base_touch_signature := by
  intro ok
  have bad : RDM ⊑ₚ Mut := ok.2.2.2.2
  cases bad

def constructor_rule_field : field_def := ⟨⟨.RDA, .RDM_f, 0⟩, 0⟩
def constructor_rule_signature : constructor_sig := ⟨Imm_c, [⟨RDM, 0⟩]⟩
def constructor_rule_class : class_def :=
  ⟨⟨Imm_c, 1, some 0⟩, ⟨[constructor_rule_field], ⟨constructor_rule_signature⟩, []⟩⟩
def constructor_rule_CT : class_table := [witness_class, constructor_rule_class]

theorem rdm_constructor_parameter_is_adapted_with_immutable_field :
    wf_constructor constructor_rule_CT 1 constructor_rule_signature := by
  refine ⟨rfl, ?_, [constructor_rule_field], .inheritFields (d := constructor_rule_class)
    (p := 0) rfl rfl (.root (d := witness_class) rfl rfl), rfl, .cons (.refl (by decide) (by decide)) .nil⟩
  intro t mem
  simp [constructor_rule_signature] at mem
  subst t
  exact ⟨.refl (by decide), by decide⟩

def witness_heap : heap := [⟨⟨.Mut_r, 0⟩, []⟩]
def witness_renv : r_env := ⟨[.Iot 0]⟩
def witness_senv : s_env := [witness_type]

theorem witness_runtime_configuration_well_formed :
    wf_r_config witness_CT witness_senv witness_renv witness_heap := by
  refine config_of_values witness_class_table_well_formed ?_ ⟨by decide, ?_⟩
    (i := 0) (ctx := .Mut_r) rfl rfl (.cons ?_ .nil)
  · intro i dom
    change i < 1 at dom
    have : i = 0 := by omega
    subst i
    exact ⟨⟨⟨.Mut_r, 0⟩, []⟩, rfl, ⟨RDM_c, rfl, by decide, rfl⟩, [],
      .root (d := witness_class) rfl rfl, rfl, .nil⟩
  · intro t mem
    simp [witness_senv] at mem
    subst t
    exact ⟨.refl (by decide), by decide⟩
  · exact ⟨⟨.Mut_r, 0⟩, rfl, .refl (by decide), .inl trivial⟩

end Pico
