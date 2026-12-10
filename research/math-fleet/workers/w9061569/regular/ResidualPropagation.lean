import Mathlib

namespace Erdos552

/-- Algebraic energy bounds after the two sign masses have been identified. -/
theorem residual_propagation_bounds (d D E M Y : ℤ)
    (hM : 0 ≤ M) (hME : 2*M ≤ E)
    (hlo : d*E-2*M^2 ≤ Y)
    (hhi : Y ≤ (D-1)*E+2*M^2) :
    2*d*E-E^2 ≤ 2*Y ∧ 2*Y ≤ 2*(D-1)*E+E^2 := by
  have h : 0 ≤ (E-2*M)*(E+2*M) :=
    mul_nonneg (by omega) (by omega)
  constructor <;> nlinarith

/-- At residual energy two, a four-unit second image is impossible for d>=4. -/
theorem residual_propagation_two (d Y : ℤ) (hd : 4 ≤ d)
    (h : 2*d*2-2^2 ≤ 2*Y) : 4 < Y := by omega

/-- The signed minority bound implies the rounded cut bound. -/
theorem residual_propagation_minority (k p m : ℤ)
    (hp : 0 ≤ p) (hm : 0 ≤ m) (hpk : p ≤ k-1) (hmk : m ≤ k-1) :
    k*|p-m| ≤ k*(p+m)-2*p*m-2*min p m := by
  rcases le_total m p with h | h
  · rw [abs_of_nonneg (by omega : 0 ≤ p-m), min_eq_right h]
    have H : 0 ≤ m*(k-1-p) := mul_nonneg hm (by omega)
    nlinarith
  · rw [abs_of_nonpos (by omega : p-m ≤ 0), min_eq_left h]
    have H : 0 ≤ p*(k-1-m) := mul_nonneg hp (by omega)
    nlinarith

/-- Exact arithmetic of the four-coordinate switch correction. -/
theorem residual_propagation_switch (u v : ℝ) :
    2*u*v = ((u+v)^2-(u-v)^2)/2 := by ring

end Erdos552

#print axioms Erdos552.residual_propagation_bounds
#print axioms Erdos552.residual_propagation_two
#print axioms Erdos552.residual_propagation_minority
#print axioms Erdos552.residual_propagation_switch
