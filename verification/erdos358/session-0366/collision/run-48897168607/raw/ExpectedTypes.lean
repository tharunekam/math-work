import E358Collision0366

/-!
# Independent contracts for the separated-collision length component

These statements retain every cut-order and equal-weight hypothesis. They
check only individual collision constraints, not the registered counting H2.
-/

namespace E358Collision0366Expected

theorem separated_length_lt {a b c d : ℕ} (hab : a < b) (hbc : b < c)
    (hcd : c < d)
    (heq : Erdos358PrimeBlocks.total a + Erdos358PrimeBlocks.total d =
      Erdos358PrimeBlocks.total b + Erdos358PrimeBlocks.total c) :
    d - c < b - a :=
  Erdos358PrimeBlocks.separated_length_lt hab hbc hcd heq

theorem total_mod_two (b : ℕ) : Erdos358PrimeBlocks.total b % 2 = b % 2 :=
  Erdos358PrimeBlocks.total_mod_two b

theorem block_weight_mod_two (a b : ℕ) (hab : a ≤ b) :
    (Erdos358PrimeBlocks.total b - Erdos358PrimeBlocks.total a) % 2 = (b - a) % 2 :=
  Erdos358PrimeBlocks.block_weight_mod_two a b hab

theorem separated_length_gap {a b c d : ℕ} (hab : a < b) (hbc : b < c)
    (hcd : c < d)
    (heq : Erdos358PrimeBlocks.total a + Erdos358PrimeBlocks.total d =
      Erdos358PrimeBlocks.total b + Erdos358PrimeBlocks.total c) :
    d - c + 2 ≤ b - a :=
  Erdos358PrimeBlocks.separated_length_gap hab hbc hcd heq

end E358Collision0366Expected
