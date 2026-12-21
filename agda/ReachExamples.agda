module ReachExamples where

open import Syntax
open import Lookup
open import Reachability
open import Agda.Builtin.Bool

cycle : Heap
cycle = obj (rt mutR 0) (ref 1 ∷ nullV ∷ []) ∷
        obj (rt mutR 0) (ref 0 ∷ ref 2 ∷ []) ∷
        obj (rt immR 0) (ref 3 ∷ []) ∷ []

test : Loc → Loc → Bool
test i j with reachable-dec cycle i j
... | left _ = true
... | right _ = false

two-hops : test 0 2 ≡ true
two-hops = refl

cycle-edge : test 1 0 ≡ true
cycle-edge = refl

unreachable : test 2 0 ≡ false
unreachable = refl

dangling : test 0 3 ≡ false
dangling = refl

outside : test 3 3 ≡ false
outside = refl
