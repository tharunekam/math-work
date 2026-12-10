import Mathlib

namespace Erdos552

/-- Four consecutive even nonincreasing rank drops cannot have two
    equal adjacent pair sums of residue two modulo four. -/
theorem binary_rank_pair_plateau (a b c d : ℕ)
    (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (ha : a % 2 = 0) (hb : b % 2 = 0)
    (hc : c % 2 = 0) (hd : d % 2 = 0)
    (heq : a + b = c + d) : (a + b) % 4 = 0 := by
  omega

/-- Equal parity of successive ranks gives an even rank drop. -/
theorem binary_rank_even_drop (a b : ℕ) (h : b ≤ a)
    (hp : a % 2 = b % 2) : (a - b) % 2 = 0 := by
  omega

/-- The most balanced even split realizes each even observed drop. -/
theorem binary_rank_balanced_split (r : ℕ) (hr : r % 2 = 0) :
    2 * ((r + 2) / 4) + 2 * (r / 4) = r ∧
    2 * (r / 4) ≤ 2 * ((r + 2) / 4) := by
  omega

/-- Local necessary and sufficient boundary condition for consecutive
    balanced splits. -/
theorem binary_rank_split_boundary (r s : ℕ)
    (hr : r % 2 = 0) (hs : s % 2 = 0) (h : s ≤ r) :
    2 * ((s + 2) / 4) ≤ 2 * (r / 4) ↔
      s < r ∨ r % 4 = 0 := by
  omega

/-- For a symmetric binary-field matrix with zero row sums, the square
    has zero diagonal. This is the even-power diagonal identity. -/
theorem binary_square_hollow {ι : Type*} [Fintype ι]
    (A : Matrix ι ι (ZMod 2)) (symm : ∀ i j, A i j = A j i)
    (rows : ∀ i, ∑ j, A i j = 0) (i : ι) : (A * A) i i = 0 := by
  classical
  rw [Matrix.mul_apply]
  calc
    ∑ j, A i j * A j i = ∑ j, A i j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [symm j i]
      have h : ∀ x : ZMod 2, x * x = x := by decide
      exact h (A i j)
    _ = 0 := rows i

end Erdos552

#print axioms Erdos552.binary_rank_pair_plateau
#print axioms Erdos552.binary_rank_even_drop
#print axioms Erdos552.binary_rank_balanced_split
#print axioms Erdos552.binary_rank_split_boundary
#print axioms Erdos552.binary_square_hollow
