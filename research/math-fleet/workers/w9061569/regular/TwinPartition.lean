import Mathlib

namespace Erdos552

/-- Balanced off-diagonal block sums give the exact paired residue. -/
theorem twin_pair_mod_four :
    ∀ a b x y : ZMod 4,
      (a = 1 ∨ a = 3) → (b = 1 ∨ b = 3) → a * x = b * y →
      2 * x * y - x - y = if a ≠ b ∧ (x = 1 ∨ x = 3) then 2 else 0 := by
  decide

/-- Even diagonal block sums contribute the negative quotient trace. -/
theorem twin_diagonal_mod_four :
    ∀ x : ZMod 4, (x = 0 ∨ x = 2) → x * (x - 1) = -x := by
  decide

/-- The prescribed negative spectral roots cancel the principal degree. -/
theorem twin_trace_cancellation (u : ℤ) :
    2 * u * ((4 * u + 1) - 1) = 8 * u ^ 2 := by
  ring

/-- The centered spectral gap dominates the maximum rounding loss. -/
theorem twin_cut_gap (k : ℝ) (hk : 5 ≤ k) :
    k ^ 2 ≤ (8 / 5 : ℝ) * (k - 1) ^ 2 := by
  nlinarith [sq_nonneg (k - 5)]

end Erdos552

#print axioms Erdos552.twin_pair_mod_four
#print axioms Erdos552.twin_diagonal_mod_four
#print axioms Erdos552.twin_trace_cancellation
#print axioms Erdos552.twin_cut_gap
