module Pico.Immutable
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
open Pico.Dispatch
open Pico.Properties
open Pico.HeapChange
open Pico.CallFrame
open Pico.Soundness
open Pico.Reachability
open Pico.Writes

noeq type protected_field (t:class_table) (c f:nat) =
  | Protected : k:assignability{k == Final \/ k == RDA} -> sf_assignability_rel t c f k -> protected_field t c f
noeq type guard (t:class_table) (c f:nat) (m:method_scope) =
  | ByField : protected_field t c f -> guard t c f m
  | ByScope : p:unit{strict_scope m} -> guard t c f m
let unchanged (j:heap) (i:nat) (o:obj) (f:nat) =
  u:obj{gget j i == Some u /\ u.rt_type == o.rt_type /\ gget u.fields_map f == gget o.fields_map f}
let protected_mut (#t:class_table) (#c #f:nat) (#m:method_scope) (a:q)
  (#k:assignability{slot_view m a k == Assignable}) (sf:sf_assignability_rel t c f k)
  (g:guard t c f m) : Lemma (a == Mut) =
  match g with
  | ByScope _ -> ()
  | ByField (Protected _ d) -> sf_assignability_deterministic_rel sf d
let sub_guard (#t:class_table) (#c #f:nat) (#m:method_scope) (s:method_scope{scope_sub s m})
  (g:guard t c f m) : Tot (guard t c f s) =
  match g with ByField p -> ByField p | ByScope _ -> concrete_assignability_submethod s m; ByScope ()
let other_slot (h:heap) (l f:nat) (v:value) (i:nat) (o:obj{gget h i == Some o}) (n:nat{i <> l \/ n <> f})
  : Tot (unchanged (update_field h l f v) i o n) =
  match gget h l with
  | None -> o
  | Some d ->
    let u = set_fields_map d (update d.fields_map f v) in
    if i = l then (update_same h l u; update_diff d.fields_map f n v; u)
    else (update_diff h l i u; o)

let runtime_scope (#t:class_table) (#h:heap) (#r:r_env) (#g #z:s_env) (#m:method_scope)
  (#x #n #y:nat) (#xs:list var) (w:config t g r h) (ht:stmt_typing t m g (SCall x n y xs) z)
  (i:nat{gget r.vars y == Some (Iot i)}) (#c:nat{r_basetype h i == Some c}) (#d:method_def)
  (fd:find_method t n c d) : Lemma (scope_sub d.msignature.mscope m) =
  let TCall _ _ _ _ a _ _ _ _ _ stat _ _ _ = ht in runtime_call_scope_eq w y a i fd stat

let rec shallow_abstract_immutability (#t:class_table) (#r #s:r_env) (#h #j:heap) (#g #z:s_env) (#m:method_scope)
  (#a:stmt) (w:config t g r h) (ht:stmt_typing t m g a z) (ev:eval_stmt t r h a OK s j)
  (i:nat) (o:obj{gget h i == Some o /\ o.rt_type.rqtype == Imm_r}) (n:nat)
  (protect:guard t o.rt_type.rctype n m)
  : Tot (unchanged j i o n) (decreases ev) =
  match ev with
  | Write _ _ x f _ l d _ v _ _ _ ->
    let TWrite _ _ b _ _ _ _ _ _ _ sf _ = ht in
    let (| _, u |) = wf_config_variable_typable w x b l in
    let _ = u.actual in
    if l = i && n = f then (
      protected_mut b.sqtype (sf_assignability_subtyping u.base sf) protect;
      o)
    else other_slot h l f v i o n
  | New _ _ _ b c _ _ vs k -> heap_extension_preserves_objects h (fresh_obj k b c vs) i; o
  | Call _ _ x name y xs l _ d fd vs _ _ _ body _ ->
    let sel,cfg = typed_call_target #t #h #r #g #z #m #x #name #y #xs w ht l fd vs in
    runtime_scope #t #h #r #g #z #m #x #name #y #xs w ht l fd;
    shallow_abstract_immutability cfg sel.well_formed.typed body i o n (sub_guard d.msignature.mscope protect)
  | Seq _ _ _ _ _ _ _ _ _ e d ->
    let TSeq _ _ _ _ _ u v = ht in
    let mid = shallow_abstract_immutability w u e i o n protect in
    shallow_abstract_immutability (preservation_pico w u e) v d i mid n protect
  | _ -> o

let shallow_abstract_immutability_with_end (#t:class_table) (#r #s:r_env) (#h #j:heap) (#g #z:s_env) (#m:method_scope)
  (#a:stmt) (w:config t g r h) (ht:stmt_typing t m g a z) (ev:eval_stmt t r h a OK s j)
  (i:nat) (o:obj{gget h i == Some o /\ o.rt_type.rqtype == Imm_r}) (n:nat)
  (u:obj{gget j i == Some u /\ u.rt_type == o.rt_type}) (p:guard t o.rt_type.rctype n m)
  : Lemma (gget o.fields_map n == gget u.fields_map n) =
  let _ = shallow_abstract_immutability w ht ev i o n p in ()

let imm_step_preserves_imm (#t:class_table) (#r:r_env) (#h:heap) (#g:s_env) (w:config t g r h)
  (l:nat) (o:obj{gget h l == Some o /\ o.rt_type.rqtype == Imm_r}) (i:nat{i < length h})
  (n:nat{gget o.fields_map n == Some (Iot i)}) (#q:q_f{q == RDM_f \/ q == Imm_f})
  (mut:sf_mutability_rel t o.rt_type.rctype n q)
  : Tot (u:obj{gget h i == Some u /\ u.rt_type.rqtype == Imm_r}) =
  let wh = w.objects l in
  let Mutability f (Lookup _ fs) = mut in
  collect_fields_deterministic_rel wh.collected fs;
  let RefSlot _ _ b _ = pairs_at wh.slots_ok n (Iot i) f in
  let Some u = gget h i in
  match b.rqtype with Imm_r -> u | Mut_r -> u

let rec reachable_abs_from_imm_points_to_imm (#t:class_table) (#r:r_env) (#h:heap) (#g:s_env)
  (w:config t g r h)
  (#l #i:nat) (root:obj{gget h l == Some root /\ root.rt_type.rqtype == Imm_r})
  (path:reachable_abs t h l i)
  : Tot (u:obj{gget h i == Some u /\ u.rt_type.rqtype == Imm_r}) (decreases path) =
  match path with
  | AbsSelf _ -> root
  | AbsEdge _ _ _ n _ mut _ _ -> imm_step_preserves_imm w l root i n mut
  | AbsJoin a b ->
    let middle = reachable_abs_from_imm_points_to_imm w root a in
    reachable_abs_from_imm_points_to_imm w middle b
let protected_locset_all_imm (#t:class_table) (#r:r_env) (#h:heap) (#g:s_env) (w:config t g r h)
  (#l #i:nat) (root:obj{gget h l == Some root /\ root.rt_type.rqtype == Imm_r})
  (path:reachable_abs t h l i)
  : Tot (u:obj{gget h i == Some u /\ u.rt_type.rqtype == Imm_r}) = reachable_abs_from_imm_points_to_imm w root path

let abstract_state_preservation (#t:class_table) (#r #s:r_env) (#h #j:heap) (#g #z:s_env) (#m:method_scope)
  (#a:stmt) (w:config t g r h) (ht:stmt_typing t m g a z) (ev:eval_stmt t r h a OK s j)
  (#l #i:nat) (root:obj{gget h l == Some root /\ root.rt_type.rqtype == Imm_r})
  (path:reachable_abs t h l i)
  (o:obj{gget h i == Some o}) (n:nat) (p:protected_field t o.rt_type.rctype n)
  : Tot (unchanged j i o n) =
  let _ = protected_locset_all_imm w root path in
  shallow_abstract_immutability w ht ev i o n (ByField p)
let abstract_state_preservation_with_end (#t:class_table) (#r #s:r_env) (#h #j:heap) (#g #z:s_env) (#m:method_scope)
  (#a:stmt) (w:config t g r h) (ht:stmt_typing t m g a z) (ev:eval_stmt t r h a OK s j)
  (#l #i:nat) (root:obj{gget h l == Some root /\ root.rt_type.rqtype == Imm_r})
  (path:reachable_abs t h l i)
  (o:obj{gget h i == Some o}) (n:nat) (p:protected_field t o.rt_type.rctype n)
  (u:obj{gget j i == Some u /\ u.rt_type == o.rt_type})
  : Lemma (gget o.fields_map n == gget u.fields_map n) =
  let _ = abstract_state_preservation w ht ev root path o n p in ()
let concrete_state_preservation (#t:class_table) (#r #s:r_env) (#h #j:heap) (#g #z:s_env)
  (#a:stmt) (w:config t g r h) (ht:stmt_typing t ConcreteState g a z) (ev:eval_stmt t r h a OK s j)
  (#l #i:nat) (root:obj{gget h l == Some root /\ root.rt_type.rqtype == Imm_r})
  (path:reachable_abs t h l i)
  (o:obj{gget h i == Some o}) (n:nat)
  : Tot (unchanged j i o n) =
  let _ = protected_locset_all_imm w root path in
  shallow_abstract_immutability w ht ev i o n (ByScope ())
