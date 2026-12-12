import Mathlib

namespace Erdos552

theorem signed_cubic_lower_support (a x : ℝ) (h : -2*a ≤ x) :
    3*a^2*x-x^3 ≤ 2*a^3 := by
  have h0 : 0 ≤ x+2*a := by linarith
  have hp := mul_nonneg (sq_nonneg (x-a)) h0
  nlinarith only [hp]

theorem signed_cubic_upper_support (M x : ℝ) (h : x ≤ M) :
    4*x^3-3*M^2*x ≤ M^3 := by
  have h0 : 0 ≤ M-x := by linarith
  have hp := mul_nonneg (sq_nonneg (2*x+M)) h0
  nlinarith only [hp]

theorem signed_cubic_trace_ledger (d : ℝ) :
    (d^2+d/2)*(12*d+1)-(2*d+1)^3 =
      (4*d+1)*(d^2+d/2-(2*d+1)) := by ring

theorem signed_cubic_upper_ledger (d : ℝ) :
    (d^2+d/2+1)*(12*d+1)-(2*d+1)^3 =
      (4*d+1)*(d^2+d/2+1-(2*d+1))+8*d := by ring

theorem signed_cubic_family_gap (u : ℝ) (hu : 0 < u) :
    (4*u+1)^2 < 4*(4*u^2+3*u)+1 := by nlinarith

theorem signed_cubic_family_factor (u : ℤ) :
    2*(4*u^2+3*u)+1 = (4*u+1)*(2*u+1) := by ring

theorem signed_cubic_single_sector (T q d C : ℝ)
    (hT : 0 < T) (hq : q < 4*d+1) (hC : 0 ≤ C) :
    q*T ≠ (4*d+1)*T+C := by
  have h := mul_lt_mul_of_pos_right hq hT
  linarith

end Erdos552

#print axioms Erdos552.signed_cubic_lower_support
#print axioms Erdos552.signed_cubic_upper_support
#print axioms Erdos552.signed_cubic_trace_ledger
#print axioms Erdos552.signed_cubic_upper_ledger
#print axioms Erdos552.signed_cubic_family_gap
#print axioms Erdos552.signed_cubic_family_factor
#print axioms Erdos552.signed_cubic_single_sector
