module Pico.Confinement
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
open Pico.Immutable

noeq type confined (p:nat -> Type0) (b i:nat) =
 | Old : p i -> confined p b i
 | Fresh : u:unit{b <= i} -> confined p b i
noeq type raw_edge (h:heap) (i j:nat) = {
 source:o:obj{gget h i == Some o};
 index:index:nat{gget source.fields_map index == Some (Iot j)}
}
let inside (p:nat -> Type0) (b:nat) (vs:list value) =
 x:nat -> i:nat{gget vs x == Some (Iot i)} -> Tot (confined p b i)
noeq type closed_state (p:nat -> Type0) (b:nat) (r:r_env) (h:heap) = {
 roots:inside p b r.vars;
 follow:i:nat -> j:nat -> confined p b i -> raw_edge h i j -> Tot (confined p b j)
}
let wf_config_value_dom (#t:class_table) (#g:s_env) (#r:r_env) (#h:heap)
 (w:config t g r h) (x:nat) (i:nat{gget r.vars x == Some (Iot i)}) : Lemma (i < length h) =
 let _ = w.env_ok in forall_nth_error (valid_value h) r.vars x (Iot i)
let wf_raw_edge_target_dom (#t:class_table) (#h:heap) (w:wf_heap t h)
 (#i #j:nat) (e:raw_edge h i j) : Lemma (j < length h) =
 let o = w i in let Some f = gget o.defs e.index in
 let RefSlot _ _ _ _ = pairs_at o.slots_ok e.index (Iot j) f in
 match gget h j with Some _ -> ()
let initial_state_is_confined (#t:class_table) (#g:s_env) (#r:r_env) (#h:heap)
 (w:config t g r h) : Tot (closed_state (initial_reachable h r) (length h) r h) =
 {roots=(fun x i -> wf_config_value_dom w x i; Old (FromVar x i (Self i)));
  follow=(fun i j c e ->
    wf_raw_edge_target_dom w.objects e;
    let Old (FromVar x k path) = c in
    Old (FromVar x k (Join path (Edge {src=e.source;slot=e.index}))))}
let eval_expr_preserves_confinement (#p:nat -> Type0) (#b:nat) (#r:r_env) (#h:heap)
 (w:closed_state p b r h) (#t:class_table) (#e:expr) (#i:nat)
 (d:eval_expr t r h e (Iot i) OK r h) : Tot (confined p b i) =
 match d with
 | VarE x _ -> w.roots x i
 | ReadE x k o n _ -> w.follow k i (w.roots x k) {source=o;index=n}



let raw_edge_after_update (h:heap) (x f:nat) (v:value) (o:obj{gget h x == Some o})
 (i j:nat) (e:raw_edge (update_field h x f v) i j)
 : Tot (either (raw_edge h i j) (u:unit{i == x /\ v == Iot j})) =
 let d = set_fields_map o (update o.fields_map f v) in
 if i <> x then (update_diff h x i d; Inl {source=e.source;index=e.index}) else
 (update_same h x d;
  if f = e.index then (update_same o.fields_map f v; Inr ())
  else (update_diff o.fields_map f e.index v; Inl {source=o;index=e.index}))
let raw_edge_after_append (h:heap) (o:obj) (i j:nat) (e:raw_edge (h @ [o]) i j)
 : Tot (either (raw_edge h i j) (n:nat{i == length h /\ gget o.fields_map n == Some (Iot j)})) =
 FStar.List.Tot.Properties.append_length h [o]; gget_dom (h @ [o]) i e.source;
 if i = length h then (get_last h o; Inr e.index)
 else (get_old h i o; Inl {source=e.source;index=e.index})
let env_confined_lookup_list (#p:nat -> Type0) (#b:nat) (#r:list value)
 (w:inside p b r) (xs:list nat) (vs:list value{lookup_list r xs == Some vs})
 : Tot (inside p b vs) = fun x i -> w (lookup_index r xs vs x (Iot i)) i
let env_confined_update (#p:nat -> Type0) (#b:nat) (#r:list value)
 (w:inside p b r) (x:nat) (v:value) (ok:(i:nat{v == Iot i} -> Tot (confined p b i)))
 : Tot (inside p b (update r x v)) =
 fun y i -> if x = y then (update_same r x v; ok i) else (update_diff r x y v; w y i)

noeq type effect_ok (p:nat -> Type0) (b:nat) (h:heap) (s:r_env) (j:heap) = {
 closed:closed_state p b s j;
 outside:i:nat{i < b} -> (p i -> Lemma False) -> Lemma (gget j i == gget h i)
}
let rec run_closed (#p:nat -> Type0) (#b:nat) (#r:r_env) (#h:heap{b <= length h})
 (w:closed_state p b r h) (#t:class_table) (#a:stmt) (#k:outcome) (#s:r_env) (#j:heap)
 (ev:eval_stmt t r h a k s j) : Tot (effect_ok p b h s j) (decreases ev) =
 match ev with
 | Local _ _ _ _ ->
   {closed={roots=(fun x i -> FStar.List.Tot.Properties.append_length r.vars [Null_a]; (if x = length r.vars then get_last r.vars Null_a else get_old r.vars x Null_a); w.roots x i);
            follow=w.follow}; outside=(fun _ _ -> ())}
 | Assign _ _ x _ e v d ->
   {closed={roots=env_confined_update w.roots x v (fun i -> eval_expr_preserves_confinement w #t #e #i d);
            follow=w.follow}; outside=(fun _ _ -> ())}
 | New _ _ x q c xs _ vs z ->
   let o = fresh_obj z q c vs in
   {closed={roots=env_confined_update w.roots x (Iot (length h)) (fun _ -> Fresh ());
            follow=(fun i l u e -> match raw_edge_after_append h o i l e with
             | Inl old -> w.follow i l u old
             | Inr n -> env_confined_lookup_list w.roots xs vs n l)};
    outside=(fun i _ -> get_old h i o)}
 | Write _ _ x f y l o _ v _ _ mode ->
   if mode <> Assignable then {closed=w;outside=(fun _ _ -> ())} else
   {closed={roots=w.roots;follow=(fun i m u e -> match raw_edge_after_update h l f v o i m e with
            | Inl old -> w.follow i m u old
            | Inr _ -> w.roots y m)};
    outside=(fun i no -> if i = l then (let Old a = w.roots x l in no a)
                         else update_diff h l i (set_fields_map o (update o.fields_map f v)))}
 | Call _ _ x _ y xs l _ d _ vs mode u _ body v ->
   let cw:closed_state p b (frame l vs) h =
     {roots=(fun n i -> if n = 0 then w.roots y i else env_confined_lookup_list w.roots xs vs (n-1) i);
      follow=w.follow} in
   let res = run_closed cw body in
   if mode <> OK then res else
   {closed={roots=env_confined_update w.roots x v (fun i -> res.closed.roots d.mbody.mreturn i);
            follow=res.closed.follow};outside=res.outside}
 | Seq _ _ _ _ _ _ _ _ _ d e ->
   heap_grows d;
   let u = run_closed w d in let v = run_closed u.closed e in
   Mkeffect_ok #p #b #h #s #j v.closed (fun i no -> u.outside i no; v.outside i no)
 | Stop _ _ _ _ _ _ _ d -> run_closed w d
 | _ -> {closed=w;outside=(fun _ _ -> ())}



let eval_stmt_preserves_confinement (#p:nat -> Type0) (#b:nat) (#r:r_env) (#h:heap{b <= length h})
 (w:closed_state p b r h) (#t:class_table) (#a:stmt) (#k:outcome) (#s:r_env) (#j:heap)
 (ev:eval_stmt t r h a k s j) : Tot (closed_state p b s j) = (run_closed w ev).closed
let confined_eval_preserves_old_object (#p:nat -> Type0) (#b:nat) (#r:r_env) (#h:heap{b <= length h})
 (w:closed_state p b r h) (#t:class_table) (#a:stmt) (#s:r_env) (#j:heap)
 (ev:eval_stmt t r h a OK s j) (i:nat{i < b}) (no:p i -> Lemma False)
 : Lemma (gget j i == gget h i) = (run_closed w ev).outside i no
let eval_preserves_old_unreachable_object (#t:class_table) (#g:s_env) (#r:r_env) (#h:heap)
 (w:config t g r h) (#a:stmt) (#s:r_env) (#j:heap) (ev:eval_stmt t r h a OK s j)
 (i:nat{i < length h}) (no:initial_reachable h r i -> Lemma False)
 : Lemma (gget j i == gget h i) = confined_eval_preserves_old_object (initial_state_is_confined w) ev i no
let extract_receiver_from_wf_config (#t:class_table) (#g:s_env) (#r:r_env) (#h:heap)
 (w:config t g r h) : Tot (i:nat{this_loc r.vars == Some i /\ i < length h} & k:q_r{r_muttype h i == Some k}) =
 let i = get_this_exists_from_wf_r_config w in (| i, receiver_mutability_exists_from_bound h i |)
let subtype_safe_implies_safe (#t:class_table) (#a #d:qualified_type) (u:qualified_subtype t a d)
 : Lemma (nonmutable a ==> nonmutable d) = qualified_type_subtype_q_subtype u
let rec reachable_dom (#h:heap) (#i #j:nat) (path:reachable h i j)
 : Lemma (j < length h) (decreases path) =
 match path with Self _ -> () | Edge e -> heap_edge_target_dom e | Join _ p -> reachable_dom p
let env_respects (p:nat -> Type0) (g:s_env) (r:r_env) =
 x:nat -> a:qualified_type{gget g x == Some a} -> i:nat{gget r.vars x == Some (Iot i)} ->
 p i -> Lemma (nonmutable a)
let confinement_from_all_readonly_env (#t:class_table) (#g:s_env) (#r:r_env) (#h:heap)
 (w:config t g r h) (ok:unit{all nonmutable g})
 : Tot (env_respects (initial_reachable h r) g r) = fun x a _ _ -> forall_nth_error nonmutable g x a
let runtime_getObj_app_left_equal (h:heap) (o:obj) (i:nat{i < length h})
 : Lemma (gget h i == gget (h @ [o]) i) = get_old h i o
let reachable_locations_from_initial_env_dom (#h:heap) (#r:r_env) (#i:nat) (p:initial_reachable h r i)
 : Lemma (i < length h) = let FromVar _ _ path = p in reachable_dom path
