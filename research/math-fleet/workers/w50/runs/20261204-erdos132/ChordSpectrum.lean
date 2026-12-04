import Mathlib

namespace Erdos132.ChordSpectrum

/-- Eliminate the squared half-difference from two axis-aligned ellipses.
The first ellipse has center zero. The second is translated along the mean axis. -/
theorem common_midpoint_equation
    {p q r s a b u v : ℝ}
    (h₁ : p * u^2 + q * v^2 = 1)
    (h₂ : r * (a + b*u)^2 + s * (b*v)^2 = 1) :
    (q*r*b^2-s*b^2*p)*u^2 + (2*q*r*a*b)*u +
      (q*r*a^2+s*b^2-q) = 0 := by
  linear_combination q*h₂ - s*b^2*h₁

/-- A quadratic with a nonzero linear coefficient cannot vanish at three
pairwise distinct real numbers, including when its quadratic coefficient vanishes. -/
theorem not_three_midpoints {P Q R x y z : ℝ} (hQ : Q ≠ 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : P*x^2+Q*x+R = 0) (hy : P*y^2+Q*y+R = 0)
    (hz : P*z^2+Q*z+R = 0) : False := by
  have secant (u v : ℝ) (hne : u ≠ v)
      (hu : P*u^2+Q*u+R = 0) (hv : P*v^2+Q*v+R = 0) :
      P*(u+v)+Q = 0 := by
    have e : (u-v)*(P*(u+v)+Q) = 0 := by linear_combination hu-hv
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hne)
  have e₁ := secant x y hxy hx hy
  have e₂ := secant x z hxz hx hz
  have e : P*(y-z) = 0 := by linear_combination e₁-e₂
  have hP := (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr hyz)
  apply hQ
  simpa [hP] using e₁

/-- The mean and half-difference of a pair of cosine samples satisfy
the cleared-denominator ellipse equation. -/
theorem cosine_pair_ellipse (t h : ℝ) :
    Real.sin h ^ 2 * ((Real.cos (t-h)+Real.cos (t+h))/2)^2 +
    Real.cos h ^ 2 * ((Real.cos (t-h)-Real.cos (t+h))/2)^2 =
    Real.sin h ^ 2 * Real.cos h ^ 2 := by
  rw [Real.cos_sub, Real.cos_add]
  linear_combination (Real.sin h ^ 2 * Real.cos h ^ 2) * Real.sin_sq_add_cos_sq t

end Erdos132.ChordSpectrum

#print axioms Erdos132.ChordSpectrum.common_midpoint_equation
#print axioms Erdos132.ChordSpectrum.not_three_midpoints
#print axioms Erdos132.ChordSpectrum.cosine_pair_ellipse
