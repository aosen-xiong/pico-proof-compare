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
