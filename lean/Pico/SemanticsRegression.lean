import Pico.Bigstep

namespace Pico
open q q_r value eval_result method_scope a
variable {ct : class_table} {h h' : heap} {s s' : s_env} {r r' : r_env} {mt : method_scope}
  {x f y : Var} {st : stmt} {i j : Loc} {c d : class_name} {vs ws us : List value}
  {qr : q_r} {t : qualified_type}

theorem allocation_then_skip_executes {k args vals obj adapted}
    (recv : runtime_getVal r 0 = some (Iot i)) (get : runtime_lookup_list r args = some vals)
    (mu : r_muttype h i = some qr) (eq : vpa_mutability_object_creation qr k = adapted)
    (eo : obj = Obj.mk ⟨adapted,c⟩ vals) (eh : h' = h ++ [obj])
    (er : r' = set_vars r (update x (Iot h.length) r.vars)) :
    eval_stmt ct r h (.SSeq (.SNew x k c args) .SSkip) OK r' h' := by
  subst_vars
  exact .seq (.new recv get mu) .skip

theorem field_write_npe_executes (get : runtime_getVal r x = some Null_a) :
    eval_stmt ct r h (.SFldWrite x f y) NPE r h := .writeNpe get

theorem sequence_propagates_npe {t} (ev : eval_stmt ct r h st NPE r' h') :
    eval_stmt ct r h (.SSeq st t) NPE r' h' := .seqFail ev (by decide)

theorem field_write_mutation_exception_executes {o k old new}
    (val : runtime_getVal r x = some (Iot i)) (get : runtime_getObj h i = some o)
    (field : getVal o.fields_map f = some old) (slot : sf_assignability_rel ct o.rt_type.rctype f k)
    (rhs : runtime_getVal r y = some new) (final : runtime_vpa_assignability o.rt_type.rqtype k = Final) :
    eval_stmt ct r h (.SFldWrite x f y) MUTATIONEXP r h := .mutation val get field slot rhs final

theorem sequence_propagates_mutation_exception {t} (ev : eval_stmt ct r h st MUTATIONEXP r' h') :
    eval_stmt ct r h (.SSeq st t) MUTATIONEXP r' h' := .seqFail ev (by decide)

end Pico
