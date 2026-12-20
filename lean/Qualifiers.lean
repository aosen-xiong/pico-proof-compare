namespace Pico
inductive Q where
  | mutQ | imm | rdm | ro | lost | bot
  deriving DecidableEq
open Q

def sub (x y : Q) : Prop :=
  (x = y ∧ x ≠ lost) ∨ y = ro ∨ x = bot

theorem lost_subtype_refl : ¬ sub lost lost := by
  simp [sub]
end Pico
