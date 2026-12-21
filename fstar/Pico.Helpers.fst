module Pico.Helpers
open Pico.Syntax
open FStar.List.Tot

let rec gget (#a:Type0) (xs:list a) (i:nat)
  : Tot (o:option a{Some? o <==> i < length xs}) (decreases xs) =
  match xs with
  | [] -> None
  | x::ys -> if i = 0 then Some x else gget ys (i-1)

let rec update (#a:Type0) (xs:list a) (i:nat) (v:a)
  : Tot (ys:list a{length ys == length xs}) (decreases xs) =
  match xs with
  | [] -> []
  | x::ys -> if i = 0 then v::ys else x::update ys (i-1) v

let rec lookup_list (#a:Type0) (xs:list a) (args:list nat)
  : Tot (option (list a)) (decreases args) =
  match args with
  | [] -> Some []
  | i::rest ->
    match gget xs i, lookup_list xs rest with
    | Some x, Some ys -> Some (x::ys)
    | _ -> None

let rec static_getType_list_preserves_length (g:s_env) (args:list var) (ts:list qualified_type)
  : Lemma (requires lookup_list g args == Some ts) (ensures length ts == length args) (decreases args) =
  match args, ts with
  | _::ns, _::us -> static_getType_list_preserves_length g ns us
  | _ -> ()

let rec update_same (#a:Type0) (xs:list a) (i:nat) (v:a)
  : Lemma (requires i < length xs) (ensures gget (update xs i v) i == Some v) (decreases xs) =
  match xs with
  | _::ys -> if i > 0 then update_same ys (i-1) v
let rec update_diff (#a:Type0) (xs:list a) (i j:nat) (v:a)
  : Lemma (requires i <> j) (ensures gget (update xs i v) j == gget xs j) (decreases xs) =
  match xs with
  | [] -> ()
  | _::ys -> if i > 0 && j > 0 then update_diff ys (i-1) (j-1) v
let update_length (#a:Type0) (xs:list a) (i:nat) (v:a) : Lemma
  (length (update xs i v) == length xs) = ()

let gget_dom (#a:Type0) (xs:list a) (i:nat) (x:a) : Lemma
  (gget xs i == Some x ==> i < length xs) = ()
let gget_not_dom (#a:Type0) (xs:list a) (i:nat) : Lemma
  (gget xs i == None ==> i >= length xs) = ()
let gget_Some (#a:Type0) (xs:list a) (i:nat) : Lemma
  (i < length xs ==> (exists x. gget xs i == Some x)) =
  match gget xs i with None -> () | Some x -> ()
let rec get_last (#a:Type0) (xs:list a) (v:a)
  : Lemma (gget (xs @ [v]) (length xs) == Some v) (decreases xs) =
  match xs with [] -> () | _::ys -> get_last ys v
let rec get_old (#a:Type0) (xs:list a) (i:nat) (v:a)
  : Lemma (requires i < length xs) (ensures gget (xs @ [v]) i == gget xs i) (decreases xs) =
  match xs with _::ys -> if i > 0 then get_old ys (i-1) v

let rec all (#a:Type0) (p:a -> prop) (xs:list a) : Tot prop =
  match xs with [] -> True | x::ys -> p x /\ all p ys
let rec all2 (#a #b:Type0) (p:a -> b -> prop) (xs:list a) (ys:list b)
  : Tot prop (decreases xs) =
  match xs, ys with
  | [], [] -> True
  | x::us, y::vs -> p x y /\ all2 p us vs
  | _ -> False

let rec forall_nth_error (#a:Type0) (p:a -> prop) (xs:list a) (n:nat) (x:a)
  : Lemma (requires all p xs /\ gget xs n == Some x) (ensures p x) (decreases xs) =
  match xs with _::ys -> if n > 0 then forall_nth_error p ys (n-1) x
let rec forall_update (#a:Type0) (p:a -> prop) (xs:list a) (n:nat) (v:a)
  : Lemma (requires all p xs /\ p v /\ n < length xs)
          (ensures all p (update xs n v)) (decreases xs) =
  match xs with _::ys -> if n > 0 then forall_update p ys (n-1) v
let rec forall2_nth_error (#a #b:Type0) (p:a -> b -> prop) (xs:list a) (ys:list b) (n:nat) (x:a) (y:b)
  : Lemma (requires all2 p xs ys /\ gget xs n == Some x /\ gget ys n == Some y)
          (ensures p x y) (decreases xs) =
  match xs, ys with _::us, _::vs -> if n > 0 then forall2_nth_error p us vs (n-1) x y
let rec forall2_update (#a #b:Type0) (p:a -> b -> prop) (xs:list a) (ys:list b) (n:nat) (v:a)
  : Lemma (requires all2 p xs ys /\ n < length ys /\ (forall y. gget ys n == Some y ==> p v y))
          (ensures all2 p (update xs n v) ys) (decreases xs) =
  match xs, ys with _::us, _::vs -> if n > 0 then forall2_update p us vs (n-1) v

let runtime_getObj_Some (h:heap) (i:nat) : Lemma
  (i < length h ==> (exists t vs. gget h i == Some {rt_type=t; fields_map=vs})) =
  match gget h i with None -> () | Some o -> ()
let nth_error_Some_exists (#a:Type0) (xs:list a) (i:nat) : Lemma
  (i < length xs ==> (exists x. gget xs i == Some x)) = gget_Some xs i
let find_class_Some (t:class_table) (i:nat) : Lemma
  (i < length t ==> (exists d. gget t i == Some d)) = gget_Some t i

let runtime_getObj_dom (xs:heap) (i:nat) (v:obj) : Lemma (gget xs i == Some v ==> i < length xs) = gget_dom xs i v
let runtime_getObj_not_dom (xs:heap) (i:nat) : Lemma (gget xs i == None ==> i >= length xs) = gget_not_dom xs i
let runtime_getObj_update_same (xs:heap) (i:nat) (v:obj) : Lemma
  (requires i < length xs) (ensures gget (update xs i v) i == Some v) = update_same xs i v
let runtime_getObj_update_diff (xs:heap) (i:nat) (j:nat) (v:obj) : Lemma
  (requires i <> j) (ensures gget (update xs i v) j == gget xs j) = update_diff xs i j v
let runtime_getObj_last2 (xs:heap) (i:nat) (v:obj) : Lemma
  (requires i < length xs) (ensures gget (xs @ [v]) i == gget xs i) = get_old xs i v
let runtime_getObj_last (xs:heap) (v:obj) : Lemma
  (gget (xs @ [v]) (length xs) == Some v) = get_last xs v

let runtime_getVal_dom (xs:r_env) (i:nat) (v:value) : Lemma (gget xs.vars i == Some v ==> i < length xs.vars) = gget_dom xs.vars i v
let runtime_getVal_not_dom (xs:r_env) (i:nat) : Lemma (gget xs.vars i == None ==> i >= length xs.vars) = gget_not_dom xs.vars i
let runtime_getVal_update_same (xs:r_env) (i:nat) (v:value) : Lemma
  (requires i < length xs.vars) (ensures gget (update xs.vars i v) i == Some v) = update_same xs.vars i v
let runtime_getVal_update_diff (xs:r_env) (i:nat) (j:nat) (v:value) : Lemma
  (requires i <> j) (ensures gget (update xs.vars i v) j == gget xs.vars j) = update_diff xs.vars i j v
let runtime_getVal_last2 (xs:r_env) (i:nat) (v:value) : Lemma
  (requires i < length xs.vars) (ensures gget (xs.vars @ [v]) i == gget xs.vars i) = get_old xs.vars i v
let runtime_getVal_last (xs:r_env) (v:value) : Lemma
  (gget (xs.vars @ [v]) (length xs.vars) == Some v) = get_last xs.vars v

let static_getType_dom (xs:s_env) (i:nat) (v:qualified_type) : Lemma (gget xs i == Some v ==> i < length xs) = gget_dom xs i v
let static_getType_not_dom (xs:s_env) (i:nat) : Lemma (gget xs i == None ==> i >= length xs) = gget_not_dom xs i
let static_getType_last (xs:s_env) (v:qualified_type) : Lemma
  (gget (xs @ [v]) (length xs) == Some v) = get_last xs v

let getVal_dom (xs:fields_mapping) (i:nat) (v:value) : Lemma (gget xs i == Some v ==> i < length xs) = gget_dom xs i v
let getVal_not_dom (xs:fields_mapping) (i:nat) : Lemma (gget xs i == None ==> i >= length xs) = gget_not_dom xs i

let find_class_dom (xs:class_table) (i:nat) (v:class_def) : Lemma (gget xs i == Some v ==> i < length xs) = gget_dom xs i v
