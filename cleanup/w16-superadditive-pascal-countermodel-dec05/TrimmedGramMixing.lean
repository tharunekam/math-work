import Mathlib

namespace W16TrimmedGramMixing

/-- Degree shifting cancels the signed-degree term in the off-diagonal Gram entry. -/
theorem shifted_gram_entry (a qi qj gram s delta : ℤ)
    (h : gram = s - 1 - 4 * delta - a * (qi + qj)) :
    gram + a * qi + a * qj = s - 1 - 4 * delta := by
  rw [h]
  ring

/-- Removing a diagonal contribution costs at most its absolute bound. -/
theorem shift_abs_bound (z u a b : ℝ)
    (hzu : |z + u| ≤ a) (hu : |u| ≤ b) : |z| ≤ a + b := by
  calc
    |z| = |(z + u) + (-u)| := congrArg abs (by ring)
    _ ≤ |z + u| + |-u| := abs_add_le _ _
    _ ≤ a + b := by
      rw [abs_neg]
      exact add_le_add hzu hu

#print axioms shifted_gram_entry
#print axioms shift_abs_bound

end W16TrimmedGramMixing
