# Q01 — qualifier subtyping

Use the six constructors Mut, Imm, RDM, RO, Lost and Bot. Follow rocq/Subtyping.v and antt/src/Subtyping.antt.

For any qualifiers x and y, x is a subtype of y exactly when at least one rule applies.

- x equals y and x differs from Lost.
- y equals RO.
- x equals Bot.

Prove that Lost is not a subtype of itself. Retain Lost as a subtype of RO and Bot as a subtype of Lost. Prove transitivity for arbitrary triples. The first four starter files address only the negative reflexivity result. They use a decision predicate for this finite relation. When comparing proof length, record the representation difference from the inductive Rocq and AnTT versions.
