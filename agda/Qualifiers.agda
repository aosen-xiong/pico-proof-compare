module Qualifiers where

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

data Q : Set where
  mut imm rdm ro lost bot : Q

sub : Q → Q → Bool
sub bot _ = true
sub _ ro = true
sub mut mut = true
sub imm imm = true
sub rdm rdm = true
sub _ _ = false

lost_subtype_refl : sub lost lost ≡ false
lost_subtype_refl = refl

-- Evidence for the three Rocq constructors. Lost has no reflexive case.
data Ordinary : Q → Set where
  m : Ordinary mut
  i : Ordinary imm
  r : Ordinary rdm
  o : Ordinary ro
  b : Ordinary bot

infix 4 _⊑_
data _⊑_ : Q → Q → Set where
  same : ∀ {x} → Ordinary x → x ⊑ x
  read : ∀ {x} → x ⊑ ro
  bottom : ∀ {x} → bot ⊑ x

q_subtype_trans : ∀ {x y z} → x ⊑ y → y ⊑ z → x ⊑ z
q_subtype_trans (same _) yz = yz
q_subtype_trans bottom _ = bottom
q_subtype_trans read (same _) = read
q_subtype_trans read read = read

sound : ∀ {x y} → x ⊑ y → sub x y ≡ true
sound (same m) = refl
sound (same i) = refl
sound (same r) = refl
sound (same o) = refl
sound (same b) = refl
sound (read {mut}) = refl
sound (read {imm}) = refl
sound (read {rdm}) = refl
sound (read {ro}) = refl
sound (read {lost}) = refl
sound (read {bot}) = refl
sound bottom = refl

complete : (x y : Q) → sub x y ≡ true → x ⊑ y
complete bot _ _ = bottom
complete _ ro _ = read
complete mut mut _ = same m
complete imm imm _ = same i
complete rdm rdm _ = same r

data Empty : Set where

lost-irreflexive : lost ⊑ lost → Empty
lost-irreflexive (same ())
