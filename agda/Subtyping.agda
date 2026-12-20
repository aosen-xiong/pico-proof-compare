module Subtyping where

open import Syntax

data ScopeSub : Scope → Scope → Set where
  self : ∀ {s} → ScopeSub s s
  ca : ScopeSub concreteS abstractS
  ra : ScopeSub readonlyS abstractS
  ta : ScopeSub transitiveS abstractS
  tc : ScopeSub transitiveS concreteS
  tr : ScopeSub transitiveS readonlyS

concrete_assignability_submethod : ∀ {a b} → Strict b → ScopeSub a b → Strict a
concrete_assignability_submethod h self = h
concrete_assignability_submethod cs tc = ts

readonly_state_submethod : ∀ {a b} → Readonly b → ScopeSub a b → Readonly a
readonly_state_submethod h self = h
readonly_state_submethod rs tr = ts

get : ∀ {A : Set} → List A → Nat → Maybe A
get [] _ = nothing
get (x ∷ _) zero = just x
get (_ ∷ xs) (suc i) = get xs i

data InDom {A : Set} : List A → Nat → Set where
  first : ∀ {x xs} → InDom (x ∷ xs) zero
  next : ∀ {x xs i} → InDom xs i → InDom (x ∷ xs) (suc i)

parent : CT → ClassName → Maybe ClassName
parent table c with get table c
... | nothing = nothing
... | just d = ClassSig.parent (Class.sig d)

data Base (table : CT) : ClassName → ClassName → Set where
  identity : ∀ {c} → InDom table c → Base table c c
  chain : ∀ {c d e} → Base table c d → Base table d e → Base table c e
  extends : ∀ {c d} → InDom table c → InDom table d → parent table c ≡ just d → Base table c d

data Qualified (table : CT) : Ty → Ty → Set where
  direct : ∀ {a b} → InDom table (Ty.cls a) → InDom table (Ty.cls b) →
           Ty.qual a ⊑ Ty.qual b → Base table (Ty.cls a) (Ty.cls b) → Qualified table a b
  via : ∀ {a b c} → Qualified table a b → Qualified table b c → Qualified table a c
  reflexive : ∀ {a} → InDom table (Ty.cls a) → Ordinary (Ty.qual a) → Qualified table a a

qualified_type_subtype_base_subtype : ∀ {table a b} → Qualified table a b → Base table (Ty.cls a) (Ty.cls b)
qualified_type_subtype_base_subtype (direct _ _ _ h) = h
qualified_type_subtype_base_subtype (via h k) =
  chain (qualified_type_subtype_base_subtype h) (qualified_type_subtype_base_subtype k)
qualified_type_subtype_base_subtype (reflexive h _) = identity h

qualified_type_subtype_q_subtype : ∀ {table a b} → Qualified table a b → Ty.qual a ⊑ Ty.qual b
qualified_type_subtype_q_subtype (direct _ _ h _) = h
qualified_type_subtype_q_subtype (via h k) =
  q_subtype_trans (qualified_type_subtype_q_subtype h) (qualified_type_subtype_q_subtype k)
qualified_type_subtype_q_subtype (reflexive _ h) = same h

base_subtype_domain : ∀ {table c d} → Base table c d → Σ (InDom table c) (λ _ → InDom table d)
base_subtype_domain (identity h) = h , h
base_subtype_domain (chain h k) = fst (base_subtype_domain h) , snd (base_subtype_domain k)
base_subtype_domain (extends h k _) = h , k
