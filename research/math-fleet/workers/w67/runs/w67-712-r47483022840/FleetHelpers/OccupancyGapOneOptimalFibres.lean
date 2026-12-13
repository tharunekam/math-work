import Mathlib

namespace FleetHelpers.OccupancyGapOneOptimalFibres

theorem beta_step (m r H G : ℝ) (h : H = m*r*(G-H)) :
    (m*r+1)*H = m*r*G := by
  calc
    (m*r+1)*H = m*r*H+H := by ring
    _ = m*r*H+m*r*(G-H) := by rw [← h]
    _ = m*r*G := by ring

theorem lower_threshold_identity (x B a : ℝ) :
    (x+B)*x-(x+B)*a-x*x = (B-a)*x-B*a := by
  ring

theorem upper_threshold_identity (x A a b : ℝ) :
    (x+A)*x*x-(x+A)*a*x+(x+A)*b-x*x*x =
      (A-a)*x*x-A*a*x+(x+A)*b := by
  ring

theorem lower_threshold (x B a : ℝ) (h : B*a < (B-a)*x) :
    0 < (x+B)*x-(x+B)*a-x*x := by
  rw [lower_threshold_identity]
  exact sub_pos.mpr h

theorem rank_three_threshold :
    3*(7:ℕ)^3 > (7+1)^2*(3*(7-3+1)+1) ∧
    3*(8:ℕ)^3 < (8+1)^2*(3*(8-3+1)+1) := by
  norm_num

theorem rank_three_gain : (1458:ℚ)/4459 < (2187:ℚ)/6656 := by
  norm_num

end FleetHelpers.OccupancyGapOneOptimalFibres
