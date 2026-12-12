import Mathlib

open scoped BigOperators
namespace MO460505.Q84HighIncidence

-- A projected plane has 13 points, but its sum of incidences is >= 27.
theorem high_exists (v : Fin 13 → ℤ) (h : 27 ≤ ∑ i, v i) :
    ∃ i, 3 ≤ v i := by
  by_contra! hn
  have hb : (∑ i : Fin 13, v i) ≤ ∑ _i : Fin 13, (2 : ℤ) :=
    Finset.sum_le_sum (fun i _ => by have hi := hn i; omega)
  norm_num at hb
  omega

-- Local surplus: n1 is the number of multiplicity-one points,
-- w is the sum of v-2 at multiplicities >=3.
theorem local_surplus (s n1 w ell : ℤ)
    (hs : s = 27 + 3 * ell) (hw : s = 26 + w - n1) :
    w = 1 + 3 * ell + n1 := by
  omega

-- An exceptional plane supported only by triple points needs at least four;
-- an exceptional plane with a multiplicity-five point needs a second high point.
theorem special_pair (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b ∧ b ≤ 1)
    (h : 4 ≤ a + 3 * b) :
    (b = 0 → 4 ≤ a) ∧ (b = 1 → 1 ≤ a) := by
  omega

-- Full rank at ell=0 or 2 by cardinality of the lifted odd support.
theorem full_rank_cardinality (r n : ℕ) (hr : r ≤ 5)
    (hn : n = 121 ∨ n = 113) (hd : 3 ^ (5 - r) ∣ n) :
    r = 5 := by
  rcases hn with rfl | rfl <;> interval_cases r <;> first | rfl | norm_num at hd

end MO460505.Q84HighIncidence

#print axioms MO460505.Q84HighIncidence.high_exists
#print axioms MO460505.Q84HighIncidence.local_surplus
#print axioms MO460505.Q84HighIncidence.special_pair
#print axioms MO460505.Q84HighIncidence.full_rank_cardinality
