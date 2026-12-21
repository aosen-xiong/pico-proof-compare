module Pico.HeapChange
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

noeq type grows (h j:heap) = {
  larger:u:unit{length h <= length j};
  old:(i:nat{i < length h} -> Lemma (r_type h i == r_type j i))
}
let grow_typed (#t:class_table) (#h #j:heap) (#i:nat) (#a:qualified_type) (#k:q_r)
  (g:grows h j) (v:wf_r_typable t h i a k) : Tot (wf_r_typable t j i a k) =
  let b = v.actual in g.old i; {actual=b; base=v.base}
let rec grow_env (#t:class_table) (#h #j:heap) (#k:q_r) (#vs:list value) (#ts:s_env)
  (g:grows h j) (w:pairs (typed_value t h k) vs ts)
  : Tot (pairs (typed_value t j k) vs ts) (decreases w) =
  match w with
  | PNil -> PNil
  | PCons x tail ->
    match x with
    | NullVal a -> PCons (NullVal a) (grow_env g tail)
    | RefVal i a v -> PCons (RefVal i a (grow_typed g v)) (grow_env g tail)
let rec grow_slots (#t:class_table) (#h #j:heap) (#k:q_r) (#vs:list value) (#fs:list field_def)
  (g:grows h j) (w:pairs (slot_ok t h k) vs fs)
  : Tot (pairs (slot_ok t j k) vs fs) (decreases w) =
  match w with
  | PNil -> PNil
  | PCons x tail ->
    match x with
    | NullSlot f -> PCons (NullSlot f) (grow_slots g tail)
    | RefSlot i f b path -> g.old i; PCons (RefSlot i f b path) (grow_slots g tail)
let rec grow_valid (#h #j:heap) (g:grows h j) (vs:list value)
  : Lemma (requires all (valid_value h) vs) (ensures all (valid_value j) vs) (decreases vs) =
  let _ = g.larger in
  match vs with [] -> () | v::xs -> grow_valid g xs
let grow_config (#t:class_table) (#r:r_env) (#h #j:heap) (#a:s_env)
  (w:config t a r h) (g:grows h j) (wh:wf_heap t j) : Tot (config t a r j) =
  let _ = w.env_ok in let _ = g.larger in
  let i = get_this_exists_from_wf_r_config w in
  grow_valid g r.vars; g.old i;
  {table=w.table; objects=wh; env_ok=(); correspondence=(fun l k -> grow_env g (w.correspondence l k))}
let put_grows (h:heap) (n f:nat) (v:value) : Tot (grows h (update_field h n f v)) =
  update_field_length h n f v;
  {larger=(); old=(fun i ->
    match gget h n with
    | None -> ()
    | Some u ->
      let d = set_fields_map u (update u.fields_map f v) in
      if i = n then update_same h n d else update_diff h n i d)}
let append_grows (h:heap) (d:obj) : Tot (grows h (h @ [d])) =
  append_length h [d]; {larger=(); old=(fun i -> heap_extension_preserves_objects h d i)}
let move_object (#t:class_table) (#h #j:heap) (#i:nat) (g:grows h j)
  (u:wf_obj t h i) (_:unit{gget j i == Some u.item}) : Tot (wf_obj t j i) =
  {item=u.item; defs=u.defs; collected=u.collected; slots_ok=grow_slots g u.slots_ok}
let put_heap (#t:class_table) (#h:heap) (wh:wf_heap t h) (n:nat) (u:obj{gget h n == Some u})
  (#i:nat) (#d:field_def) (#v:value) (fd:field_lookup t u.rt_type.rctype i d)
  (slot:slot_ok t h u.rt_type.rqtype v d) : Tot (wf_heap t (update_field h n i v)) =
  let g = put_grows h n i v in
  update_field_length h n i v;
  let fresh = set_fields_map u (update u.fields_map i v) in
  fun l ->
    if l = n then (
      update_same h n fresh;
      let old = wh n in
      let Lookup fs layout = fd in
      collect_fields_deterministic_rel old.collected layout;
      let slots = pairs_update old.slots_ok i slot in
      {item=fresh; defs=fs; collected=layout; slots_ok=grow_slots g slots})
    else (update_diff h n l fresh; move_object g (wh l) ())

let write_qualifier (k r z:q_r) (a b:q) (m:method_scope) (f:field_def) : Lemma
  (context_ok r a k /\ context_ok z b k /\ qsub b (field_view m a f).sqtype ==>
   heap_ok z (vpa_mutability_rec_fld r f.ftype.mutability)) =
  match f.ftype.mutability with Mut_f | RDM_f | RO_f | Imm_f -> ()
let write_slot (#t:class_table) (#h:heap) (#k:q_r) (#v:value) (#b:qualified_type)
  (r:q_r) (a:q{context_ok r a k}) (m:method_scope) (f:field_def) (w:typed_value t h k v b)
  (s:qualified_subtype t b (field_view m a f)) : Tot (slot_ok t h r v f) =
  match w with
  | NullVal _ -> NullSlot f
  | RefVal i _ u ->
    qualified_type_subtype_q_subtype s;
    write_qualifier k r u.actual.rqtype a b.sqtype m f;
    RefSlot i f u.actual (BaseTrans u.base (qualified_type_subtype_base_subtype s))

let preservation_fldwrite_ok (#t:class_table) (#r #s:r_env) (#h #j:heap) (#g #z:s_env) (#m:method_scope)
  (#x #f #y:nat) (w:config t g r h) (ht:stmt_typing t m g (SFldWrite x f y) z)
  (ev:eval_stmt t r h (SFldWrite x f y) OK s j) : Tot (config t z s j) =
  let TWrite _ _ a _ b _ _ d fd _ _ sub = ht in
  let Write _ _ _ _ _ l o _ v _ _ _ = ev in
  let i = get_this_exists_from_wf_r_config w in
  let k = receiver_mutability_exists_from_bound h i in
  let env = w.correspondence i k in
  let RefVal _ _ self = pairs_at env x (Iot l) a in
  let _ = self.actual in
  let right = pairs_at env y v b in
  let slot = write_slot o.rt_type.rqtype a.sqtype m d right sub in
  let field = field_inheritance_subtyping self.base fd in
  grow_config w (put_grows h l f v) (put_heap w.objects l o field slot)

let preservation_fldwrite_ok_abstract_state (#t:class_table) (#r:r_env) (#h #j:heap) (#g #z:s_env)
  (#x #f #y:nat) (w:config t g r h) (ht:stmt_typing t AbstractState g (SFldWrite x f y) z)
  (ev:eval_stmt t r h (SFldWrite x f y) OK r j) : Tot (config t z r j) =
  preservation_fldwrite_ok w ht ev
let preservation_fldwrite_ok_readonly_state (#t:class_table) (#r:r_env) (#h #j:heap) (#g #z:s_env)
  (#x #f #y:nat) (w:config t g r h) (ht:stmt_typing t ReadonlyState g (SFldWrite x f y) z)
  (ev:eval_stmt t r h (SFldWrite x f y) OK r j) : Tot (config t z r j) =
  preservation_fldwrite_ok w ht ev

let append_heap (#t:class_table) (#h:heap) (wh:wf_heap t h)
  (d:obj{wf_rtypeuse t d.rt_type.rqtype d.rt_type.rctype}) (#fs:list field_def)
  (layout:collect_fields t d.rt_type.rctype fs)
  (slots:pairs (slot_ok t h d.rt_type.rqtype) d.fields_map fs) : Tot (wf_heap t (h @ [d])) =
  let g = append_grows h d in
  append_length h [d]; pairs_len slots;
  fun i ->
    if i = length h then (
      get_last h d;
      {item=d; defs=fs; collected=layout; slots_ok=grow_slots g slots})
    else (get_old h i d; move_object g (wh i) ())

let allowed (b d:q_c) : prop = vpa_mutability_bound (bound_q b) d == bound_q b
let create_ok (k:q_r) (b d:q_c) : Lemma
  (allowed b d ==> agrees (vpa_mutability_object_creation k b) d /\
    context_ok (vpa_mutability_object_creation k b) (bound_q b) k) =
  match b with Mut_c | Imm_c | RDM_c -> ()
let init_qual (k r:q_r) (b d:q_c) (x p:q) (f:q_f) : Lemma
  (allowed b d /\ context_ok r x k /\ qsub x (view b p) /\
   qsub (view d p) (vpa_mutability_constructor_fld d f) ==>
   heap_ok r (vpa_mutability_rec_fld (vpa_mutability_object_creation k b) f)) =
  match f with Mut_f | Imm_f | RDM_f | RO_f -> ()
let rec init_list (#t:class_table) (#h:heap) (#k:q_r) (b:q_c) (d:q_c{allowed b d})
  (#vs:list value) (#ts #ps:s_env) (#fs:list field_def)
  (vals:pairs (typed_value t h k) vs ts) (args:pairs (qualified_subtype t) ts (map (adapt b) ps))
  (params:pairs (fun a f -> qualified_subtype t (adapt d a) (init_type d f)) ps fs)
  : Tot (pairs (slot_ok t h (vpa_mutability_object_creation k b)) vs fs) (decreases params) =
  match params with
  | PNil -> let PNil = args in let PNil = vals in PNil
  | PCons #_ #_ #_ #p #f #_ #_ sub rest ->
    let PCons #_ #_ #_ #a #_ #_ #_ s ss = args in
    let PCons #_ #_ #_ #v #_ #_ #_ x xs = vals in
    let slot : slot_ok t h (vpa_mutability_object_creation k b) v f =
      match x with
      | NullVal _ -> NullSlot f
      | RefVal i _ u ->
        qualified_type_subtype_q_subtype s; qualified_type_subtype_q_subtype sub;
        init_qual k u.actual.rqtype b d a.sqtype p.sqtype f.ftype.mutability;
        let path = BaseTrans (qualified_type_subtype_base_subtype s) (qualified_type_subtype_base_subtype sub) in
        RefSlot i f u.actual (BaseTrans u.base path) in
    PCons slot (init_list b d xs ss rest)

let preservation_new_ok (#t:class_table) (#r #s:r_env) (#h #j:heap) (#g #z:s_env) (#m:method_scope)
  (#x #c:nat) (#b:q_c) (#ys:list var) (w:config t g r h) (ht:stmt_typing t m g (SNew x b c ys) z)
  (ev:eval_stmt t r h (SNew x b c ys) OK s j) : Tot (config t z s j) =
  let TNew _ _ a _ ts _ _ _ u args sub = ht in
  let New _ _ _ _ _ _ i vs k = ev in
  constructor_sig_lookup_dom t c u;
  let ctor = constructor_lookup_wf w.table c u in
  let _ = ctor.ctor_ok in
  let d = fresh_obj k b c vs in
  create_ok k b u.cqualifier;
  assert (wf_rtypeuse t d.rt_type.rqtype c);
  let self = get_this_exists_from_wf_r_config w in
  get_this_var_mapping_runtime_getVal r self;
  let values = runtime_lookup_list_preserves_typing w i k ys vs ts in
  let slots = init_list b u.cqualifier values args ctor.params_ok in
  let wh = append_heap w.objects d ctor.layout slots in
  let grown = grow_config w (append_grows h d) wh in
  r_muttype_app_preserve_old h i d;
  get_last h d;
  let fresh = {sqtype=bound_q b;sctype=c} in
  let good : wf_r_typable t j (length h) fresh k = {actual=d.rt_type; base=BaseRefl c} in
  let value_ok = widen_value wh (RefVal (length h) fresh good) sub in
  config_update grown x a (Iot (length h)) (fun _ _ -> value_ok)
