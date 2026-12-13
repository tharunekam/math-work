import Mathlib

namespace FleetHelpers.OccupancySelectedClockPairOverlap

theorem pair_identity (c b : ℝ) :
    1 - 2*c*b + c*b^2 = (1-c*b)^2 + c*(1-c)*b^2 := by ring

theorem shared_gain (c b z : ℝ) (hc : 0 ≤ c) (hcz : c ≤ z) (hz : z ≤ 1) :
    (c*b)^2*(1-z) ≤ c*(1-c)*b^2 := by
  have hcz' : c ≤ 1 := hcz.trans hz
  have h : c*(1-z) ≤ 1-c := by
    have h' : c*(1-z) ≤ 1-z := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hcz') (sub_nonneg.mpr hz)]
    linarith
  calc
    (c*b)^2*(1-z) = c*b^2*(c*(1-z)) := by ring
    _ ≤ c*b^2*(1-c) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = c*(1-c)*b^2 := by ring

theorem relative_pair (c b z : ℝ) (hc : 0 ≤ c) (hcz : c ≤ z) (hz : z ≤ 1)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    (1-c*b)^2*(1+(c*b)^2*(1-z)) ≤ 1-2*c*b+c*b^2 := by
  have hR0 : 0 ≤ c*b := mul_nonneg hc hb
  have hR1 : c*b ≤ 1 := by
    calc
      c*b ≤ 1*b := mul_le_mul_of_nonneg_right (hcz.trans hz) hb
      _ ≤ 1 := by simpa using hb1
  have hf : (1-c*b)^2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hR1) hR0]
  have hd : 0 ≤ (c*b)^2*(1-z) := by positivity
  have hm := mul_le_mul_of_nonneg_right hf hd
  have hs := shared_gain c b z hc hcz hz
  calc
    (1-c*b)^2*(1+(c*b)^2*(1-z)) =
        (1-c*b)^2+(1-c*b)^2*((c*b)^2*(1-z)) := by ring
    _ ≤ (1-c*b)^2+1*((c*b)^2*(1-z)) := add_le_add_right hm _
    _ = (1-c*b)^2+(c*b)^2*(1-z) := by ring
    _ ≤ (1-c*b)^2+c*(1-c)*b^2 := add_le_add_right hs _
    _ = 1-2*c*b+c*b^2 := (pair_identity c b).symm

theorem merge_relative (x y a b : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    x*y*(1+a+b) ≤ (x*(1+a))*(y*(1+b)) := by
  apply le_of_sub_nonneg
  calc
    0 ≤ x*y*a*b := by positivity
    _ = _ := by ring

theorem exact_rank14_gap5_gain :
    (997680192473585119086309035306 : ℚ)/10^30 <
      997680192473585119086325956582/10^30 := by norm_num

theorem exact_rank14_gap6_gain :
    (999165554031112847245985768693 : ℚ)/10^30 <
      999165554031112847245986735464/10^30 := by norm_num

end FleetHelpers.OccupancySelectedClockPairOverlap
