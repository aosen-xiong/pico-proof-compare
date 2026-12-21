module Pico.Bigstep
open Pico.Syntax
open Pico.Helpers
open Pico.Subtyping
open Pico.ViewpointAdaptation
open Pico.Lookup
open Pico.Typing
open Pico.Refinement
open FStar.List.Tot
open Pico.Runtime

let fresh_obj (k:q_r) (b:q_c) (c:nat) (vs:list value) =
  {rt_type={rqtype=vpa_mutability_object_creation k b; rctype=c}; fields_map=vs}
let frame (i:nat) (vs:list value) = {vars=Iot i::vs}

noeq type eval_stmt (t:class_table) : r_env -> heap -> stmt -> outcome -> r_env -> heap -> Type0 =
  | Skip : r:r_env -> h:heap -> eval_stmt t r h SSkip OK r h
  | Local : r:r_env -> h:heap -> a:qualified_type -> x:var{gget r.vars x == None} ->
      eval_stmt t r h (SLocal a x) OK (set_vars r (r.vars @ [Null_a])) h
  | Assign : r:r_env -> h:heap -> x:var -> old:value{gget r.vars x == Some old} ->
      e:expr -> v:value -> eval_expr t r h e v OK r h ->
      eval_stmt t r h (SVarAss x e) OK (set_var r x v) h
  | AssignNull : r:r_env -> h:heap -> x:var -> old:value{gget r.vars x == Some old} ->
      e:expr -> v:value -> eval_expr t r h e v NPE r h ->
      eval_stmt t r h (SVarAss x e) NPE r h
  | WriteNull : r:r_env -> h:heap -> x:var{gget r.vars x == Some Null_a} -> f:nat -> y:var ->
      eval_stmt t r h (SFldWrite x f y) NPE r h
  | Write : r:r_env -> h:heap -> x:var -> f:nat -> y:var -> i:nat{gget r.vars x == Some (Iot i)} ->
      o:obj{gget h i == Some o} -> old:value{gget o.fields_map f == Some old} ->
      v:value{gget r.vars y == Some v} -> a:assignability -> sf_assignability_rel t o.rt_type.rctype f a ->
      mode:assignability{mode == vpa_assignability (runtime_q o.rt_type.rqtype) a /\
                         (mode == Assignable \/ mode == Final)} ->
      eval_stmt t r h (SFldWrite x f y) (if mode = Assignable then OK else MUTATIONEXP) r
        (if mode = Assignable then update_field h i f v else h)
  | New : r:r_env -> h:heap -> x:var -> b:q_c -> c:nat -> xs:list var ->
      i:nat{gget r.vars 0 == Some (Iot i)} -> vs:list value{lookup_list r.vars xs == Some vs} ->
      k:q_r{r_muttype h i == Some k} ->
      eval_stmt t r h (SNew x b c xs) OK (set_var r x (Iot (length h))) (h @ [fresh_obj k b c vs])
  | CallNull : r:r_env -> h:heap -> x:var -> n:nat -> y:var{gget r.vars y == Some Null_a} ->
      xs:list var -> eval_stmt t r h (SCall x n y xs) NPE r h
  | Call : r:r_env -> h:heap -> x:var -> n:nat -> y:var -> xs:list var ->
      i:nat{gget r.vars y == Some (Iot i)} -> c:nat{r_basetype h i == Some c} ->
      d:method_def -> find_method t n c d -> vs:list value{lookup_list r.vars xs == Some vs} ->
      k:outcome -> s:r_env -> j:heap ->
      eval_stmt t (frame i vs) h d.mbody.mbody_stmt k s j ->
      v:value{(k == OK ==> gget s.vars d.mbody.mreturn == Some v) /\ (k =!= OK ==> v == Null_a)} ->
      eval_stmt t r h (SCall x n y xs) k (if k = OK then set_var r x v else s) j
  | Seq : r:r_env -> h:heap -> a:stmt -> b:stmt -> s:r_env -> j:heap -> k:outcome -> u:r_env -> l:heap ->
      eval_stmt t r h a OK s j -> eval_stmt t s j b k u l -> eval_stmt t r h (SSeq a b) k u l
  | Stop : r:r_env -> h:heap -> a:stmt -> b:stmt -> s:r_env -> j:heap -> k:outcome{k <> OK} ->
      eval_stmt t r h a k s j -> eval_stmt t r h (SSeq a b) k s j

let rec eval_stmt_deterministic (#t:class_table) (#r #s #u:r_env) (#h #j #l:heap) (#a:stmt)
  (#k #m:outcome) (x:eval_stmt t r h a k s j) (y:eval_stmt t r h a m u l)
  : Lemma (k == m /\ s == u /\ j == l) (decreases x) =
  match x with
  | Skip _ _ -> (match y with Skip _ _ -> ())
  | Local _ _ _ _ -> (match y with Local _ _ _ _ -> ())
  | Assign _ _ _ _ _ _ e | AssignNull _ _ _ _ _ _ e ->
    (match y with
    | Assign _ _ _ _ _ _ f | AssignNull _ _ _ _ _ _ f -> eval_expr_deterministic e f)
  | WriteNull _ _ _ _ _ -> (match y with WriteNull _ _ _ _ _ -> ())
  | Write _ _ _ _ _ _ _ _ _ _ p _ ->
    (match y with Write _ _ _ _ _ _ _ _ _ _ q _ -> sf_assignability_deterministic_rel p q)
  | New _ _ _ _ _ _ _ _ _ -> (match y with New _ _ _ _ _ _ _ _ _ -> ())
  | CallNull _ _ _ _ _ _ -> (match y with CallNull _ _ _ _ _ _ -> ())
  | Call _ _ _ _ _ _ _ _ _ f _ _ _ _ e _ ->
    (match y with Call _ _ _ _ _ _ _ _ _ g _ _ _ _ d _ ->
      find_method_with_name_deterministic f g;
      eval_stmt_deterministic e d)
  | Seq _ _ _ _ _ _ _ _ _ e f ->
    (match y with
    | Seq _ _ _ _ _ _ _ _ _ b c -> eval_stmt_deterministic e b; eval_stmt_deterministic f c
    | Stop _ _ _ _ _ _ _ b -> eval_stmt_deterministic e b)
  | Stop _ _ _ _ _ _ _ e ->
    (match y with
    | Seq _ _ _ _ _ _ _ _ _ b _ | Stop _ _ _ _ _ _ _ b -> eval_stmt_deterministic e b)

let rec heap_grows (#t:class_table) (#r #s:r_env) (#h #j:heap) (#a:stmt) (#k:outcome)
  (e:eval_stmt t r h a k s j) : Lemma (length h <= length j) (decreases e) =
  match e with
  | Write _ _ _ f _ i _ _ v _ _ _ -> update_field_length h i f v
  | New _ _ _ b c _ _ vs q -> append_length h [fresh_obj q b c vs]
  | Call _ _ _ _ _ _ _ _ _ _ _ _ _ _ d _ | Stop _ _ _ _ _ _ _ d -> heap_grows d
  | Seq _ _ _ _ _ _ _ _ _ d f -> heap_grows d; heap_grows f
  | _ -> ()

let rec old_object (#t:class_table) (#r #s:r_env) (#h #j:heap) (#a:stmt) (#k:outcome)
  (e:eval_stmt t r h a k s j) (i:nat) (o:obj{gget h i == Some o})
  : Tot (u:obj{gget j i == Some u /\ u.rt_type == o.rt_type}) (decreases e) =
  match e with
  | Write _ _ _ f _ l d _ v _ _ mode ->
    if mode <> Assignable then o else
    let u = set_fields_map d (update d.fields_map f v) in
    if l = i then (update_same h l u; u) else (update_diff h l i u; o)
  | New _ _ _ b c _ _ vs q -> heap_extension_preserves_objects h (fresh_obj q b c vs) i; o
  | Call _ _ _ _ _ _ _ _ _ _ _ _ _ _ d _ -> old_object d i o
  | Stop _ _ _ _ _ _ _ d -> old_object d i o
  | Seq _ _ _ _ _ _ _ _ _ d f -> old_object f i (old_object d i o)
  | _ -> o

let runtime_preserves_r_type_heap (#t:class_table) (#r #s:r_env) (#h #j:heap) (#a:stmt)
  (e:eval_stmt t r h a OK s j) (i:nat) (q:runtime_type) (vs:list value{gget h i == Some {rt_type=q; fields_map=vs}})
  : Tot (ws:list value{gget j i == Some {rt_type=q; fields_map=ws}}) =
  (old_object e i {rt_type=q; fields_map=vs}).fields_map
