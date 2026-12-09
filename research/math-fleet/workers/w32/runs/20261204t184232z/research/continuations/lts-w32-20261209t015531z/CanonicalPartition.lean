import Mathlib

namespace Fleet661

/-- Elementary algebraic interface for a weighted two-class collision bound.
    The geometric hypotheses supplying the inequalities are not formalized here. -/
theorem canonical_class_two_weight (x y u v : ℝ)
    (hu : 0 < u) (hv : 0 < v) :
    (x + y)^2 * (u*v) ≤ (u*x^2 + v*y^2) * (u+v) := by
  have h := sq_nonneg (u*x-v*y)
  nlinarith [h]

/-- If two lower estimates hold for a partition, one applies to a half-mass class. -/
theorem canonical_class_half_mass (n lo hi : ℕ) (h : lo + hi = n) :
    n ≤ 2*lo ∨ n ≤ 2*hi := by omega

/-- Full-slot completion leaves the uncovered set unchanged as a set identity. -/
theorem canonical_class_erase_identity {α : Type*}
    (s t : Set α) : s \ t = (s ∪ t) \ t := by
  ext x
  simp only [Set.mem_diff, Set.mem_union]
  tauto

end Fleet661
