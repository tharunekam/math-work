import Mathlib.Tactic

namespace Erdos132.CrossDiameterHalfLens

theorem horizontal_between (a M x y : ℝ) (hM : 0 ≤ M) (hgap : M < 2*a)
    (h₁ : (x-a)^2 + y^2 ≤ M^2) (h₂ : (x+a)^2 + y^2 ≤ M^2) :
    -a < x ∧ x < a := by
  constructor
  · by_contra h
    push_neg at h
    have hp : 0 < a-x-M := by linarith
    have hq : 0 < a-x+M := by linarith
    nlinarith only [h₁, sq_nonneg y, mul_pos hp hq]
  · by_contra h
    push_neg at h
    have hp : 0 < x+a-M := by linarith
    have hq : 0 < x+a+M := by linarith
    nlinarith only [h₂, sq_nonneg y, mul_pos hp hq]

/-- Order two upper-half sites by height. Vertical separation is bounded by
the higher site's height; an original endpoint is strictly farther in the
horizontal coordinate than the lower site. -/
theorem upper_pair_lt (a M x y z w : ℝ) (hM : 0 ≤ M) (hgap : M < 2*a)
    (hx₁ : (x-a)^2 + y^2 ≤ M^2) (hx₂ : (x+a)^2 + y^2 ≤ M^2)
    (hz₁ : (z-a)^2 + w^2 ≤ M^2) (hz₂ : (z+a)^2 + w^2 ≤ M^2)
    (hw : 0 ≤ w) (hy : w ≤ y) :
    (x-z)^2 + (y-w)^2 < M^2 := by
  obtain ⟨hleft, hright⟩ := horizontal_between a M z w hM hgap hz₁ hz₂
  have hv : 0 ≤ w*(2*y-w) := mul_nonneg hw (by linarith)
  by_cases h : z ≤ x
  · have hp : 0 < a+z := by linarith
    have hq : 0 < 2*x+a-z := by linarith
    nlinarith only [hx₂, hv, mul_pos hp hq]
  · have hp : 0 < a-z := by linarith
    have hq : 0 < a+z-2*x := by linarith
    nlinarith only [hx₁, hv, mul_pos hp hq]

#print axioms horizontal_between
#print axioms upper_pair_lt

end Erdos132.CrossDiameterHalfLens
