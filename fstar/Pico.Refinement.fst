module Pico.Refinement
open Pico.Syntax
open Pico.Helpers
open Pico.Subtyping
open Pico.ViewpointAdaptation
open Pico.Typing
open FStar.List.Tot

let view (b:q_c) (x:q) = vpa_mutability_qq_abstract_state (bound_q b) x
let recv (m:method_sig) = m.mreceiver.sqtype
let retq (m:method_sig) = m.mret.sqtype
let concrete (x:q) = x = Mut || x = Imm || x = RDM || x = Bot
let rb (x:q) = x = RDM || x = Bot
let mb (x:q) = x = Mut || x = Bot
let ro_rdm (x:q) = x = RDM || x = RO

let rec pairs_len (#a #b:Type0) (#r:a -> b -> Type0) (#xs:list a) (#ys:list b) (w:pairs r xs ys)
  : Lemma (length xs == length ys) (decreases w) =
  match w with PNil -> () | PCons _ tail -> pairs_len tail

let rec pairs_at (#a #b:Type0) (#r:a -> b -> Type0) (#xs:list a) (#ys:list b) (w:pairs r xs ys)
  (i:nat) (x:a{gget xs i == Some x}) (y:b{gget ys i == Some y}) : Tot (r x y) (decreases w) =
  match w with PCons h tail -> if i = 0 then h else pairs_at tail (i-1) x y

let rec method_signature_refinement_scope_eq (#t:class_table) (#a #c:method_sig) (w:refines t a c)
  : Lemma (a.mscope == c.mscope) (decreases w) =
  match w with
  | Same _ -> ()
  | Step _ _ _ _ k -> let _ = k.signature_ok in ()
  | Chain l r -> method_signature_refinement_scope_eq l; method_signature_refinement_scope_eq r
let rec method_signature_refinement_params_length (#t:class_table) (#a #c:method_sig) (w:refines t a c)
  : Lemma (length a.mparams == length c.mparams) (decreases w) =
  match w with
  | Same _ -> ()
  | Step _ _ _ _ k -> pairs_len k.parameters
  | Chain l r -> method_signature_refinement_params_length l; method_signature_refinement_params_length r
let rec method_signature_refinement_receiver_base (#t:class_table) (#a #c:method_sig) (w:refines t a c)
  (_:unit{a.mreceiver.sctype < length t})
  : Tot (base_subtype t a.mreceiver.sctype c.mreceiver.sctype) (decreases w) =
  match w with
  | Same _ -> BaseRefl a.mreceiver.sctype
  | Step _ _ _ s _ -> s
  | Chain l r ->
    let s = method_signature_refinement_receiver_base l () in
    base_subtype_domain s;
    BaseTrans s (method_signature_refinement_receiver_base r ())

// Reflexive closure is local to the summary of a path of overrides.
let below (x y:q) = x = y || x = Bot || y = RO
let compose (b d:q_c) = if d = RDM_c then b else d
let compose_in (b d:q_c) (x y z:q) : Lemma
  (below (view b y) x /\ below (view d z) y ==> below (view (compose b d) z) x) =
  match b,d with Mut_c,_ | Imm_c,_ | RDM_c,_ -> ()
let compose_out (b d:q_c) (x y z:q) : Lemma
  (below x (view b y) /\ below y (view d z) ==> below x (view (compose b d) z)) =
  match b,d with Mut_c,_ | Imm_c,_ | RDM_c,_ -> ()

let rec endpoints (#t:class_table) (#a #c:method_sig) (w:refines t a c)
  : Tot (b:q_c{below (retq a) (view b (retq c)) /\ below (view b (recv c)) (recv a)}) (decreases w) =
  match w with
  | Same _ -> RDM_c
  | Step _ _ b _ k ->
    let _ = k.signature_ok in
    qualified_type_subtype_q_subtype k.ret_sub;
    b
  | Chain #_ #_ #m #_ l r ->
    let b = endpoints l in let d = endpoints r in
    compose_in b d (recv a) (recv m) (recv c);
    compose_out b d (retq a) (retq m) (retq c);
    compose b d

let rec parameter_view (#t:class_table) (#a #c:method_sig) (w:refines t a c) (i:nat)
  (x:qualified_type{gget a.mparams i == Some x}) (y:qualified_type{gget c.mparams i == Some y})
  : Tot (b:q_c{below (retq a) (view b (retq c)) /\ below (view b y.sqtype) x.sqtype}) (decreases w) =
  match w with
  | Same _ -> RDM_c
  | Step _ _ b _ k ->
    qualified_type_subtype_q_subtype k.ret_sub;
    qualified_type_subtype_q_subtype (pairs_at k.parameters i y x);
    b
  | Chain #_ #_ #m #_ l r ->
    method_signature_refinement_params_length l;
    let Some z = gget m.mparams i in
    let b = parameter_view l i x z in let d = parameter_view r i z y in
    compose_in b d x.sqtype z.sqtype y.sqtype;
    compose_out b d (retq a) (retq m) (retq c);
    compose b d

let override_qualifier_rdm_or_bot_backwards (b:q_c) (p x:q) : Lemma
  (qsub (view b p) x /\ rb x ==> rb p) = ()
let override_parameter_rdm_or_bot_backwards (#t:class_table) (b:q_c) (p x:qualified_type)
  (s:qualified_subtype t (adapt b p) x) : Lemma (rb x.sqtype ==> rb p.sqtype) =
  qualified_type_subtype_q_subtype s; override_qualifier_rdm_or_bot_backwards b p.sqtype x.sqtype
let override_parameter_bot_backwards (#t:class_table) (b:q_c) (p x:qualified_type)
  (s:qualified_subtype t (adapt b p) x) : Lemma (x.sqtype == Bot ==> p.sqtype == Bot) =
  qualified_type_subtype_q_subtype s
let override_rdm_return_to_mut_rdm_parameter_requires_parent_bot (#t:class_table) (b:q_c)
  (x y p a:qualified_type) (out:qualified_subtype t x (adapt b y)) (arg:qualified_subtype t (adapt b p) a)
  : Lemma (y.sqtype == RDM /\ x.sqtype == Mut /\ a.sqtype == RDM ==> p.sqtype == Bot) =
  qualified_type_subtype_q_subtype out; qualified_type_subtype_q_subtype arg
let override_return_concrete_or_rdm_or_bot (b:q_c) (x p:q) : Lemma
  (qsub x (view b p) /\ concrete p ==> concrete x) = ()
let override_return_bot (b:q_c) (x:q) : Lemma (qsub x (view b Bot) ==> x == Bot) = ()
let override_return_mut_or_bot (b:q_c) (x:q) : Lemma (qsub x (view b Mut) ==> mb x) = ()
let subtype_mut_or_bot (#t:class_table) (#x #p:qualified_type) (s:qualified_subtype t x p)
  : Lemma (p.sqtype == Mut ==> mb x.sqtype) = qualified_type_subtype_q_subtype s
let subtype_concrete_or_rdm_or_bot (#t:class_table) (#x #p:qualified_type) (s:qualified_subtype t x p)
  : Lemma (concrete p.sqtype ==> concrete x.sqtype) = qualified_type_subtype_q_subtype s

let method_signature_refinement_ro_receiver (#t:class_table) (#a #c:method_sig) (w:refines t a c)
  : Lemma (recv c == RO ==> recv a == RO) =
  let _ = endpoints w in ()

let method_signature_refinement_mut_receiver (#t:class_table) (#a #c:method_sig) (w:refines t a c)
  : Lemma (recv c == Mut ==> (recv a == Mut \/ recv a == RO)) =
  let _ = endpoints w in ()

let method_signature_refinement_receiver_rdm_or_bot (#t:class_table) (#a #c:method_sig) (w:refines t a c)
  : Lemma (rb (recv a) ==> rb (recv c)) =
  let _ = endpoints w in ()

let method_signature_refinement_return_concrete_or_rdm_or_bot (#t:class_table) (#a #c:method_sig) (w:refines t a c)
  : Lemma (concrete (retq c) ==> concrete (retq a)) =
  let _ = endpoints w in ()

let method_signature_refinement_return_bot (#t:class_table) (#a #c:method_sig) (w:refines t a c)
  : Lemma (retq c == Bot ==> retq a == Bot) =
  let _ = endpoints w in ()

let method_signature_refinement_return_mut_or_bot (#t:class_table) (#a #c:method_sig) (w:refines t a c)
  : Lemma (retq c == Mut ==> mb (retq a)) =
  let _ = endpoints w in ()

let method_signature_refinement_return_imm_or_bot (#t:class_table) (#a #c:method_sig) (w:refines t a c)
  : Lemma (retq c == Imm ==> (retq a == Imm \/ retq a == Bot)) =
  let _ = endpoints w in ()

let method_signature_refinement_from_rdm_receiver_shape (#t:class_table) (#a #c:method_sig) (w:refines t a c)
  : Lemma (retq c == RDM /\ ro_rdm (recv c) ==>
      (retq a == Mut ==> (recv a == Mut \/ recv a == RO)) /\ (retq a == RDM ==> ro_rdm (recv a))) =
  let _ = endpoints w in ()

let method_signature_refinement_parameter_rdm_or_bot (#t:class_table) (#a #c:method_sig) (w:refines t a c)
  (i:nat) (x:qualified_type{gget a.mparams i == Some x}) (y:qualified_type{gget c.mparams i == Some y})
  : Lemma (rb x.sqtype ==> rb y.sqtype) =
  let _ = parameter_view w i x y in ()

let method_signature_refinement_parameter_bot_backwards (#t:class_table) (#a #c:method_sig) (w:refines t a c)
  (i:nat) (x:qualified_type{gget a.mparams i == Some x}) (y:qualified_type{gget c.mparams i == Some y})
  : Lemma (x.sqtype == Bot ==> y.sqtype == Bot) =
  let _ = parameter_view w i x y in ()

let method_signature_refinement_mut_return_rdm_parameter_parent_bot (#t:class_table) (#a #c:method_sig) (w:refines t a c)
  (i:nat) (x:qualified_type{gget a.mparams i == Some x}) (y:qualified_type{gget c.mparams i == Some y})
  : Lemma (retq c == RDM /\ retq a == Mut /\ x.sqtype == RDM ==> y.sqtype == Bot) =
  let _ = parameter_view w i x y in ()

let method_signature_refinement_mut_from_rdm_has_ro_receiver (#t:class_table) (#a #c:method_sig)
  (w:refines t a c) : Lemma
  (no_mutable_roots a /\ retq c == RDM /\ ro_rdm (recv c) /\ retq a == Mut ==> recv a == RO) =
  method_signature_refinement_from_rdm_receiver_shape w
