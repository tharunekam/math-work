import Mathlib

namespace W57.DuplicateCuts

/-- Equal signed incidence columns give a common relative displacement. -/
theorem duplicate_incidence (s₁ s₂ a b : ℝ) (h : s₁ = s₂) :
    s₁*a + s₂*b = s₁*(a+b) := by
  rw [h]
  ring

/-- Opposite tangent coefficients cancel before the quadratic translation. -/
theorem parallel_cancellation (t v b₁ b₂ : ℝ) :
    (t*v+t^2*b₁)+(-t*v+t^2*b₂) = t^2*(b₁+b₂) := by
  ring

/-- The strictly positive quadratic coefficient dominates the cubic term
for a sufficiently small positive time; the quartic norm term is harmless. -/
theorem quadratic_contact_gain (t A B C : ℝ) (ht : 0 < t)
    (hsmall : 0 < A + t*B) (hC : 0 ≤ C) :
    0 < t^2*A+t^3*B+t^4*C := by
  have hp : 0 < t^2*(A+t*B) := mul_pos (by positivity) hsmall
  have hq : 0 ≤ t^4*C := mul_nonneg (by positivity) hC
  nlinarith

/-- After exact tangent cancellation, a strictly contracting quadratic
coefficient dominates the quartic correction. -/
theorem quadratic_diameter_gain (t c d N : ℝ) (ht : 0 < t) (hc : 0 < c)
    (hsmall : c*t^2*N < d) :
    -4*c*t^2*d + 4*c^2*t^4*N < 0 := by
  have h : 0 < (4*c*t^2)*(d-c*t^2*N) :=
    mul_pos (by positivity) (sub_pos.mpr hsmall)
  nlinarith

/-- Two nonparallel tangent vectors realize any prescribed relative
terminal velocity, by Cramer's rule. -/
theorem independent_span_coordinates (u₁ u₂ v₁ v₂ x y : ℝ)
    (h : u₁*v₂-u₂*v₁ ≠ 0) :
    ∃ a b : ℝ, a*u₁+b*v₁ = x ∧ a*u₂+b*v₂ = y := by
  refine ⟨(x*v₂-y*v₁)/(u₁*v₂-u₂*v₁),
    (u₁*y-u₂*x)/(u₁*v₂-u₂*v₁), ?_, ?_⟩
  · calc
      _ = x*(u₁*v₂-u₂*v₁)/(u₁*v₂-u₂*v₁) := by ring
      _ = x := by rw [mul_div_assoc, div_self h, mul_one]
  · calc
      _ = y*(u₁*v₂-u₂*v₁)/(u₁*v₂-u₂*v₁) := by ring
      _ = y := by rw [mul_div_assoc, div_self h, mul_one]

end W57.DuplicateCuts
