import Mathlib

namespace Erdos552

theorem signed_all_offsets_finite_contradiction (t n r R : ℝ)
    (ht : 328000 ≤ t) (hr0 : 0 ≤ r) (hr1 : r ≤ 9)
    (hn : n = t^2 + 28*t/5 + r)
    (hR : R ≤ 4/5 + t/250)
    (h : (3*t/2+32/5)^2 ≤ 9*n/4+13*t/2+191/10+8*R) : False := by
  nlinarith

theorem signed_all_offsets_waterfill_polynomial (t r : ℚ) :
    405*(t+1)*(t+3)*(t^2+28*t/5+r-(t+16/9)^2)
      -(t^2+28*t/5+r)*(10*(t+3)+800*(t+1))
      = 405*r*t^2+810*r*t+385*r+18*t^3-3334*t^2-7284*t-3840 := by
  ring

theorem signed_all_offsets_limiting_gaps (c : ℚ) :
    (2*c+28/5)-(2*(c+16/9)+(1/2 : ℚ)*(2/9 : ℚ)^2+(2/5 : ℚ)*(20/9 : ℚ)^2) = 2/45 ∧
    2*(3/2 : ℚ)*((2/5 : ℚ)*4*(c+4)-(1/10 : ℚ)*c)
      -(2*c+28/5)*(3/2 : ℚ)^2-13/2 = 1/10 := by
  constructor <;> ring

#print axioms Erdos552.signed_all_offsets_finite_contradiction
#print axioms Erdos552.signed_all_offsets_waterfill_polynomial
#print axioms Erdos552.signed_all_offsets_limiting_gaps

end Erdos552
