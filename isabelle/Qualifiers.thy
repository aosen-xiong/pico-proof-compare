theory Qualifiers
  imports Main
begin

datatype qualifier = MutQ | ImmQ | RDMQ | ROQ | LostQ | BotQ

definition qsub :: "qualifier ⇒ qualifier ⇒ bool" where
  "qsub x y ⟷ (x = y ∧ x ≠ LostQ) ∨ y = ROQ ∨ x = BotQ"

lemma lost_subtype_refl: "¬ qsub LostQ LostQ"
  by (simp add: qsub_def)

end
