import Mathlib

namespace Erdos552

/-- An unchanged leave-degree class can have only a small degree minority:
the scalar consequence of the centered pair-energy budget. -/
theorem leave_support_majority_budget
    (u q c K WU WB m N R : ℝ)
    (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hminor : u*q ≤ 2*WU) (henergy : c*WU ≤ K*WB)
    (hbad : WB ≤ m*N*R^2) :
    c*u*q ≤ 2*K*m*N*R^2 := by
  calc
    c*u*q = c*(u*q) := by ring
    _ ≤ c*(2*WU) := mul_le_mul_of_nonneg_left hminor hc
    _ = 2*(c*WU) := by ring
    _ ≤ 2*(K*WB) := mul_le_mul_of_nonneg_left henergy (by norm_num)
    _ ≤ 2*(K*(m*N*R^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbad hK) (by norm_num)
    _ = _ := by ring

/-- Pure-sign neighbor incidence and its second moment imply a lower
bound on support even when mixed-sign rows can cancel. -/
theorem leave_support_pure_sign (p d T R : ℝ)
    (hp : 1 ≤ p) (hd : 0 < d) (hR0 : 0 ≤ R)
    (hT : p*d ≤ T) (hcs : T^2 ≤ R*(T+p*(p-1))) :
    p*d^2 ≤ R*(d+p-1) := by
  have hp0 : 0 < p := by linarith
  by_cases h : p*d ≤ R
  · have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hd)
    have h2 : R*d ≤ R*(d+p-1) :=
      mul_le_mul_of_nonneg_left (by linarith) hR0
    nlinarith only [h1, h2]
  · have hpd : 0 ≤ p*d := mul_nonneg (le_of_lt hp0) (le_of_lt hd)
    have hTR : p*d-R ≤ T-R := by linarith
    have hpR : 0 ≤ p*d-R := by linarith
    have h1 : (p*d)*(p*d-R) ≤ T*(T-R) :=
      mul_le_mul hT hTR hpR (hpd.trans hT)
    have h2 : T*(T-R) ≤ R*p*(p-1) := by nlinarith only [hcs]
    have h3 : p*(p*d^2-R*(d+p-1)) ≤ 0 := by nlinarith only [h1,h2]
    by_contra! hbad
    have hpos := mul_pos hp0 (sub_pos.mpr hbad)
    linarith

/-- Unique exceptional neighbors cannot cancel a nonzero degree surplus. -/
theorem leave_support_unique_budget (s d T U P m : ℝ)
    (hT : s*d ≤ T) (hinc : T ≤ U+P)
    (hpairs : P ≤ s*(s-1)) (hsupport : U ≤ m+s) :
    s*(d-s) ≤ m := by nlinarith only [hT,hinc,hpairs,hsupport]

/-- In a nearly covering exceptional degree class, wrong-gap vertices
send all incidences into the bad rows. -/
theorem leave_support_wrong_gap (d D s m N T U w : ℝ)
    (hT : T ≤ s*D) (hU : N-m-s ≤ U)
    (hwrong : d*w ≤ 2*(T-U)) :
    d*w ≤ 2*(s*(D+1)+m-N) := by nlinarith only [hT,hU,hwrong]

end Erdos552

#print axioms Erdos552.leave_support_majority_budget
#print axioms Erdos552.leave_support_pure_sign
#print axioms Erdos552.leave_support_unique_budget
#print axioms Erdos552.leave_support_wrong_gap
