module Pico {
  datatype Q = Mut | Imm | RDM | RO | Lost | Bot

  predicate Sub(x: Q, y: Q)
  {
    (x == y && x != Lost) || y == RO || x == Bot
  }

  lemma LostNotReflexive()
    ensures !Sub(Lost, Lost)
  {
    reveal Sub();
  }
}
