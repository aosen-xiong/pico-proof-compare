import Pico.Helpers

namespace Pico
open method_scope q

inductive method_scope_subtype : method_scope → method_scope → Prop
  | refl {s} : method_scope_subtype s s
  | cs_as : method_scope_subtype ConcreteState AbstractState
  | rs_as : method_scope_subtype ReadonlyState AbstractState
  | ts_as : method_scope_subtype TransitiveState AbstractState
  | ts_cs : method_scope_subtype TransitiveState ConcreteState
  | ts_rs : method_scope_subtype TransitiveState ReadonlyState

theorem concrete_assignability_submethod {callee caller}
    (h : strict_assignability_method_scope caller) (sub : method_scope_subtype callee caller) :
    strict_assignability_method_scope callee := by
  cases sub <;> simp_all [strict_assignability_method_scope]

theorem readonly_state_submethod {callee caller}
    (h : readonly_state_method_scope caller) (sub : method_scope_subtype callee caller) :
    readonly_state_method_scope callee := by
  cases sub <;> simp_all [readonly_state_method_scope]

inductive q_subtype : q → q → Prop
  | refl {x} : x ≠ Lost → q_subtype x x
  | rd {x} : q_subtype x RO
  | bot {x} : q_subtype Bot x

infix:50 " ⊑ₚ " => q_subtype

theorem lost_subtype_refl : ¬ Lost ⊑ₚ Lost := by
  intro h
  cases h with
  | refl ne => exact ne rfl

theorem q_subtype_trans {x y z} (h : x ⊑ₚ y) (k : y ⊑ₚ z) : x ⊑ₚ z := by
  cases h with
  | refl => exact k
  | bot => exact .bot
  | rd => cases k <;> exact .rd

def parent_lookup (ct : class_table) (c : class_name) :=
  (find_class ct c).bind (·.signature.super)

inductive base_subtype (ct : class_table) : class_name → class_name → Prop
  | refl {c} : c < ct.length → base_subtype ct c c
  | trans {c d e} : base_subtype ct c d → base_subtype ct d e → base_subtype ct c e
  | parent {c d} : c < ct.length → d < ct.length → parent_lookup ct c = some d →
      base_subtype ct c d

inductive qualified_type_subtype (ct : class_table) : qualified_type → qualified_type → Prop
  | sub {x y : qualified_type} : x.sctype < ct.length → y.sctype < ct.length →
      x.sqtype ⊑ₚ y.sqtype → base_subtype ct x.sctype y.sctype → qualified_type_subtype ct x y
  | trans {x y z} : qualified_type_subtype ct x y → qualified_type_subtype ct y z →
      qualified_type_subtype ct x z
  | refl {x : qualified_type} : x.sctype < ct.length → x.sqtype ≠ Lost →
      qualified_type_subtype ct x x

theorem qualified_type_subtype_base_subtype {ct x y} (h : qualified_type_subtype ct x y) :
    base_subtype ct x.sctype y.sctype := by
  induction h with
  | sub _ _ _ b => exact b
  | trans _ _ ih jk => exact .trans ih jk
  | refl dom _ => exact .refl dom

theorem qualified_type_subtype_q_subtype {ct x y} (h : qualified_type_subtype ct x y) :
    x.sqtype ⊑ₚ y.sqtype := by
  induction h with
  | sub _ _ s _ => exact s
  | trans _ _ ih jk => exact q_subtype_trans ih jk
  | refl _ ne => exact .refl ne

theorem base_subtype_domain {ct c d} (h : base_subtype ct c d) :
    c < ct.length ∧ d < ct.length := by
  induction h with
  | refl dom => exact ⟨dom, dom⟩
  | trans _ _ ih jk => exact ⟨ih.1, jk.2⟩
  | parent hc hd _ => exact ⟨hc, hd⟩

end Pico
