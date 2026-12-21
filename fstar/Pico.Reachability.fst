module Pico.Reachability
open Pico.Syntax
open Pico.Helpers
open Pico.Subtyping
open Pico.ViewpointAdaptation
open Pico.Lookup
open Pico.Typing
open Pico.Refinement
open FStar.List.Tot
open Pico.Runtime

noeq type heap_edge (h:heap) (i j:nat) = {
  src:o:obj{gget h i == Some o};
  slot:f:nat{gget src.fields_map f == Some (Iot j) /\ j < length h}
}
noeq type reachable (h:heap) : nat -> nat -> Type0 =
  | Self : i:nat{i < length h} -> reachable h i i
  | Edge : #i:nat -> #j:nat -> heap_edge h i j -> reachable h i j
  | Join : #i:nat -> #j:nat -> #k:nat -> reachable h i j -> reachable h j k -> reachable h i k
let heap_edge_reachable (#h:heap) (#i #j:nat) (e:heap_edge h i j) : Tot (reachable h i j) = Edge e
let heap_edge_target_dom (#h:heap) (#i #j:nat) (e:heap_edge h i j) : Lemma (j < length h) =
  let _ = e.slot in ()
let rec reachable_source_dom (#h:heap) (#i #j:nat) (r:reachable h i j)
  : Lemma (i < length h) (decreases r) =
  match r with Self _ -> () | Edge e -> let _ = e.src in () | Join a _ -> reachable_source_dom a

noeq type edge_path (h:heap) : nat -> nat -> list nat -> Type0 =
  | EmptyPath : i:nat -> edge_path h i i []
  | Next : #i:nat -> #j:nat -> #k:nat -> #xs:list nat ->
      heap_edge h i j -> edge_path h j k xs -> edge_path h i k (j::xs)
let rec edge_path_app (#h:heap) (#i #j #k:nat) (#xs #ys:list nat)
  (a:edge_path h i j xs) (b:edge_path h j k ys) : Tot (edge_path h i k (xs @ ys)) (decreases a) =
  match a with EmptyPath _ -> b | Next e p -> Next e (edge_path_app p b)
let edge_path_tail (#h:heap) (#i #j #k:nat) (#xs:list nat) (p:edge_path h i k (j::xs))
  : Tot (edge_path h j k xs) = match p with Next _ q -> q
let rec reachable_edge_path (#h:heap) (#i #j:nat) (r:reachable h i j)
  : Tot (xs:list nat & edge_path h i j xs) (decreases r) =
  match r with
  | Self _ -> (| [], EmptyPath i |)
  | Edge e -> (| [j], Next e (EmptyPath j) |)
  | Join a b ->
    let (| xs, u |) = reachable_edge_path a in
    let (| ys, v |) = reachable_edge_path b in
    (| xs @ ys, edge_path_app u v |)

let rec edge_path_suffix (#h:heap) (#i #j:nat) (#xs:list nat) (p:edge_path h i j xs)
  (pre:list nat) (m:nat) (post:list nat{i::xs == pre @ (m::post)})
  : Tot (edge_path h m j post) (decreases pre) =
  match pre with
  | [] -> p
  | _::ys -> let Next _ tail = p in edge_path_suffix tail ys m post

let rec cut_cycle (#h:heap) (#i #j:nat) (#xs:list nat) (p:edge_path h i j xs)
  (m:nat{mem m (i::xs) /\ noRepeats (i::xs)})
  : Tot (ys:list nat{noRepeats (m::ys)} & edge_path h m j ys) (decreases p) =
  if i = m then (| xs, p |) else
  let Next _ tail = p in cut_cycle tail m

let rec edge_path_simplify (#h:heap) (#i #j:nat) (#xs:list nat) (p:edge_path h i j xs)
  : Tot (ys:list nat{noRepeats (i::ys)} & edge_path h i j ys) (decreases p) =
  match p with
  | EmptyPath _ -> (| [], EmptyPath i |)
  | Next #_ #_ #m #_ #_ e tail ->
    let (| ys, q |) = edge_path_simplify tail in
    if mem i (m::ys) then cut_cycle q i else (| m::ys, Next e q |)

let bounded (n:nat) (x:nat) : prop = x < n
let rec edge_path_nodes_dom (#h:heap) (#i #j:nat) (#xs:list nat) (p:edge_path h i j xs)
  : Lemma (requires i < length h) (ensures all (bounded (length h)) (i::xs)) (decreases p) =
  match p with
  | EmptyPath _ -> ()
  | Next e u -> heap_edge_target_dom e; edge_path_nodes_dom u

let rec omit (n:nat) (xs:list nat) : Tot (list nat) =
  match xs with [] -> [] | x::ys -> if x = n then omit n ys else x::omit n ys
let rec omit_subset (n x:nat) (xs:list nat)
  : Lemma (mem x (omit n xs) ==> mem x xs) (decreases xs) =
  match xs with [] -> () | _::ys -> omit_subset n x ys
let rec omit_bound (n:nat) (xs:list nat)
  : Lemma (requires all (bounded (n+1)) xs /\ noRepeats xs)
          (ensures all (bounded n) (omit n xs) /\ noRepeats (omit n xs) /\
            length xs == length (omit n xs) + (if mem n xs then 1 else 0)) (decreases xs) =
  match xs with
  | [] -> ()
  | x::ys -> omit_bound n ys; omit_subset n x ys
let rec distinct_bound (n:nat) (xs:list nat)
  : Lemma (requires all (bounded n) xs /\ noRepeats xs) (ensures length xs <= n) (decreases n) =
  match xs with
  | [] -> ()
  | _::_ -> omit_bound (n-1) xs; distinct_bound (n-1) (omit (n-1) xs)
let simple_edge_path_length (#h:heap) (#i #j:nat) (#xs:list nat) (p:edge_path h i j xs)
  : Lemma (requires i < length h /\ noRepeats (i::xs)) (ensures length xs < length h) =
  edge_path_nodes_dom p; distinct_bound (length h) (i::xs)

noeq type reachable_in (h:heap) (fuel i j:nat) =
  | Bounded : xs:list nat{length xs <= fuel} -> edge_path h i j xs -> reachable_in h fuel i j
let edge_path_reachable_in (#h:heap) (#i #j:nat) (#xs:list nat) (p:edge_path h i j xs)
  (fuel:nat{length xs <= fuel}) : Tot (reachable_in h fuel i j) = Bounded xs p
let rec from_path (#h:heap) (#i:nat{i < length h}) (#j:nat) (#xs:list nat) (p:edge_path h i j xs)
  : Tot (reachable h i j) (decreases p) =
  match p with
  | EmptyPath _ -> Self i
  | Next e tail -> heap_edge_target_dom e; Join (Edge e) (from_path tail)
let reachable_in_reachable (#h:heap) (#fuel:nat) (#i:nat{i < length h}) (#j:nat)
  (p:reachable_in h fuel i j) : Tot (reachable h i j) =
  let Bounded _ path = p in from_path path

noeq type decision (a:Type0) =
  | Yes : a -> decision a
  | No : (a -> Lemma False) -> decision a
let rec exists_in_list_dec (#a:Type0) (p:a -> prop) (test:(x:a -> Tot (b:bool{b <==> p x}))) (xs:list a)
  : Tot (b:bool{b <==> (exists x. memP x xs /\ p x)}) (decreases xs) =
  match xs with [] -> false | x::ys -> test x || exists_in_list_dec p test ys
let value_eq_dec (a b:value) : Tot (r:bool{r <==> a == b}) = a = b
let rec field_ref_dec (vs:list value) (j:nat)
  : Tot (decision (f:nat{gget vs f == Some (Iot j)})) (decreases vs) =
  match vs with
  | [] -> No (fun _ -> ())
  | v::ws ->
    if value_eq_dec v (Iot j) then Yes 0 else
    match field_ref_dec ws j with
    | Yes f -> Yes (f+1)
    | No absent -> No (fun f -> absent (f-1))
let heap_edge_dec (h:heap) (i j:nat) : Tot (decision (heap_edge h i j)) =
  if j >= length h then No (fun e -> heap_edge_target_dom e) else
  match gget h i with
  | None -> No (fun e -> let _ = e.src in ())
  | Some o ->
    match field_ref_dec o.fields_map j with
    | Yes f -> Yes {src=o; slot=f}
    | No absent -> No (fun e -> absent e.slot)

noeq type successor (h:heap) (fuel i j limit:nat) = {
  mid:m:nat{m < limit};
  step:heap_edge h i mid;
  rest:reachable_in h fuel mid j
}

let rec scan (h:heap) (fuel i j:nat)
  (visit:(m:nat -> Tot (decision (reachable_in h fuel m j)))) (limit:nat)
  : Tot (decision (successor h fuel i j limit)) (decreases limit) =
  if limit = 0 then No (fun s -> let _ = s.mid in ()) else
  let m = limit - 1 in
  let earlier = scan h fuel i j visit m in
  match earlier with
  | Yes s -> Yes {mid=s.mid; step=s.step; rest=s.rest}
  | No absent ->
    match heap_edge_dec h i m with
    | No no_edge -> No (fun s ->
      if s.mid = m then no_edge s.step else absent {mid=s.mid; step=s.step; rest=s.rest})
    | Yes e ->
      match visit m with
      | Yes r -> Yes {mid=m; step=e; rest=r}
      | No no_tail -> No (fun s ->
        if s.mid = m then no_tail s.rest else absent {mid=s.mid; step=s.step; rest=s.rest})

let rec bounded_search (h:heap) (fuel i j:nat)
  : Tot (decision (reachable_in h fuel i j)) (decreases fuel) =
  if i = j then Yes (Bounded [] (EmptyPath i))
  else if fuel = 0 then No (fun p ->
    let Bounded xs path = p in match path with EmptyPath _ -> () | Next _ _ -> ())
  else
    let visit = fun m -> bounded_search h (fuel-1) m j in
    match scan h (fuel-1) i j visit (length h) with
    | Yes s ->
      let Bounded xs path = s.rest in Yes (Bounded (s.mid::xs) (Next s.step path))
    | No absent -> No (fun p ->
      let Bounded xs path = p in
      let Next #_ #_ #m #_ #ys e tail = path in
      heap_edge_target_dom e;
      absent {mid=m; step=e; rest=Bounded ys tail})

let reachable_dec (h:heap) (i j:nat) : Tot (decision (reachable h i j)) =
  if i >= length h then No (fun r -> reachable_source_dom r) else
  match bounded_search h (length h) i j with
  | Yes p -> Yes (reachable_in_reachable p)
  | No absent -> No (fun r ->
    let (| _, p |) = reachable_edge_path r in
    let (| _, path |) = edge_path_simplify p in
    simple_edge_path_length path;
    absent (edge_path_reachable_in path (length h)))

noeq type reachable_abs (t:class_table) (h:heap) : nat -> nat -> Type0 =
  | AbsSelf : i:nat{i < length h} -> reachable_abs t h i i
  | AbsEdge : i:nat -> j:nat{j < length h} -> o:obj{gget h i == Some o} ->
      f:nat{gget o.fields_map f == Some (Iot j)} ->
      q:q_f{q == RDM_f \/ q == Imm_f} -> sf_mutability_rel t o.rt_type.rctype f q ->
      a:assignability{a == RDA \/ a == Final} -> sf_assignability_rel t o.rt_type.rctype f a ->
      reachable_abs t h i j
  | AbsJoin : #i:nat -> #j:nat -> #k:nat ->
      reachable_abs t h i j -> reachable_abs t h j k -> reachable_abs t h i k
noeq type initial_reachable (h:heap) (r:r_env) (j:nat) =
  | FromVar : x:nat -> i:nat{gget r.vars x == Some (Iot i)} -> reachable h i j -> initial_reachable h r j

let node (vs:list value) = {rt_type={rqtype=Mut_r; rctype=0}; fields_map=vs}
let graph_examples () : Lemma True =
  assert_norm (Yes? (reachable_dec [node [Iot 1]; node [Iot 0]] 0 1));
  assert_norm (No? (reachable_dec [node [Iot 0]; node []] 0 1));
  assert_norm (No? (reachable_dec [node [Iot 5]] 0 5));
  assert_norm (No? (reachable_dec [] 0 0));
  assert_norm (Yes? (reachable_dec [node [Iot 1]; node [Null_a; Iot 2]; node []] 0 2))
