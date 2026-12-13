import Mathlib

namespace FleetHelpers.OccupancySelectedClockMixedThirdCurvature

theorem mixed_step (a b c d e f g h x y : ℝ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    a*e + (a*f+b*e)*x + (a*g+c*e)*y + (a*h+b*g+c*f+d*e)*x*y ≤
      (a+b*x+c*y+d*x*y)*(e+f*x+g*y+h*x*y) := by
  apply le_of_sub_nonneg
  calc
    0 ≤ b*f*x^2 + c*g*y^2 + (b*h+d*f)*x^2*y +
        (c*h+d*g)*x*y^2 + d*h*x^2*y^2 := by positivity
    _ = _ := by ring

theorem third_step (a b c d e f g h x : ℝ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h)
    (hx : 0 ≤ x) :
    a*e + (a*f+b*e)*x + (a*g+b*f+c*e)*x^2 +
      (a*h+b*g+c*f+d*e)*x^3 ≤
      (a+b*x+c*x^2+d*x^3)*(e+f*x+g*x^2+h*x^3) := by
  apply le_of_sub_nonneg
  calc
    0 ≤ (b*h+c*g+d*f)*x^4 + (c*h+d*g)*x^5 + d*h*x^6 := by positivity
    _ = _ := by ring

theorem mixed_beta_mass : (2*6 : ℚ)/720 = 1/60 := by norm_num

theorem third_beta_mass : (6*6 : ℚ)/5040 = 1/140 := by norm_num

theorem exact_rank14_gap5_gain :
    (997680192473585105235325564795 : ℚ)/10^30 <
      997680192473585119086309035306/10^30 := by norm_num

theorem exact_rank14_gap6_gain :
    (999165554031112838484265664219 : ℚ)/10^30 <
      999165554031112847245985768693/10^30 := by norm_num

end FleetHelpers.OccupancySelectedClockMixedThirdCurvature
