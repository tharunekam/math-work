import Full

open MO121687Supplement

example {n : ℕ} (hn : 3 ≤ n) (j : Fin n) (x y : Fin n → ℝ)
    (hx : ∀ i, 0 < x i) (hfix : ∀ i, i ≠ j → x i = y i) (hinc : x j < y j) :
    form (prefixSums x) < form (prefixSums y) :=
  strict_coordinate hn j x y hx hfix hinc

#print axioms MO121687Supplement.strict_coordinate
