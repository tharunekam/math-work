import Mathlib

namespace FleetHelpers.DirectOutgoingCap

theorem incoming_mass_elimination {a x y e w k : ℝ} (ha : 1 ≤ a) (he : 0 ≤ e)
    (hCauchy : y^2 ≤ e*w) (hMass : (a-1)*w+y ≤ k*a-x) :
    (a-1)*y^2 ≤ e*(k*a-x-y) := by
  nlinarith only [mul_nonneg (show 0 ≤ a-1 by linarith) (sub_nonneg.mpr hCauchy),
    mul_nonneg he (sub_nonneg.mpr hMass)]

theorem opposite_mass_elimination {a b z y e k : ℝ} (ha : k ≤ a) (he : 0 ≤ e)
    (hCauchy : y^2 ≤ b*e) (hMass : (a-k)*b ≤ k*(a-z)) :
    (a-k)*y^2 ≤ e*k*(a-z) := by
  nlinarith only [mul_nonneg (show 0 ≤ a-k by linarith) (sub_nonneg.mpr hCauchy),
    mul_nonneg he (sub_nonneg.mpr hMass)]

theorem outgoing_incoming_identity {a x u s k : ℝ} (h : s=a-x+u) (hc : u ≤ (k-1)*a) :
    s ≤ k*a-x := by nlinarith only [h,hc]

theorem cauchy_low_part {a b x y : ℝ} (hb : 1 ≤ b) (h : a ≤ 1)
    (hs : a+b-a*b ≤ x+y) : 1 ≤ x+y := by
  nlinarith only [hs,mul_nonneg (show 0 ≤ 1-a by linarith) (show 0 ≤ b-1 by linarith)]

theorem equal_threshold_identity (a b : ℝ) :
    a+b-a*b=(1-a)*(a+b)+a^2 := by ring

end FleetHelpers.DirectOutgoingCap
