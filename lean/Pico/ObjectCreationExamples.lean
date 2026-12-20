import Pico.Typing

namespace Pico
open q q_c method_scope

def ex_type (u : q) : qualified_type := ⟨u, 0⟩
def ex_ctor_sig : constructor_sig := ⟨RDM_c, [ex_type RDM]⟩
def ex_class : class_def := ⟨⟨RDM_c, 0, none⟩, ⟨[], ⟨ex_ctor_sig⟩, []⟩⟩
def ex_CT : class_table := [ex_class]
def ex_senv (u : q) : s_env := [ex_type RDM, ex_type u, ex_type RO]

theorem ex_new (k : q_c) :
    stmt_typing ex_CT (ex_senv (qc2q k)) ReadonlyState (.SNew 2 k 0 [1]) (ex_senv (qc2q k)) := by
  refine .new (tx := ex_type RO) (cs := ex_ctor_sig) (tr := ex_type RDM)
    (ts := [ex_type (qc2q k)]) ⟨by cases k <;> decide, ?_⟩ rfl rfl rfl rfl (by cases k <;> decide) ?_ ?_
    (.sub (by cases k <;> decide) (by cases k <;> decide) .rd (.refl (by cases k <;> decide)))
  · intro t ht
    simp only [ex_senv, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨.refl (by decide), by decide⟩
    · cases k <;> exact ⟨.refl (by decide), by decide⟩
    · exact ⟨.rd, by decide⟩
  · cases k <;> rfl
  · cases k <;> exact .cons (.refl (by decide) (by decide)) .nil

theorem object_creation_rdm_constructor_rdm_instantiation :
    stmt_typing ex_CT (ex_senv RDM) ReadonlyState (.SNew 2 RDM_c 0 [1]) (ex_senv RDM) :=
  ex_new RDM_c

theorem object_creation_rdm_constructor_imm_instantiation :
    stmt_typing ex_CT (ex_senv Imm) ReadonlyState (.SNew 2 Imm_c 0 [1]) (ex_senv Imm) :=
  ex_new Imm_c

theorem object_creation_rdm_constructor_mut_instantiation :
    stmt_typing ex_CT (ex_senv Mut) ReadonlyState (.SNew 2 Mut_c 0 [1]) (ex_senv Mut) :=
  ex_new Mut_c

end Pico
