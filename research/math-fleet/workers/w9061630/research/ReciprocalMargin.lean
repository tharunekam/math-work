import Mathlib

namespace Erdos358FirstMoment

/-- Convert the log-weighted bounds on the two prime intervals to a single
strictly super-half reciprocal mass. -/
theorem two_interval_margin {L C A B : ℝ} (hL : 0 < L) (herr : 4*C ≤ L)
    (hA : 24*L-2*C ≤ 76*L*A) (hB : 23*L-2*C ≤ 99*L*B) :
    53/100 ≤ A+B := by
  by_contra! h
  have bad := mul_lt_mul_of_pos_left h hL
  nlinarith only [hL,herr,hA,hB,bad]

end Erdos358FirstMoment
#print axioms Erdos358FirstMoment.two_interval_margin
