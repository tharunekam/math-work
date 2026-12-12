import Mathlib

namespace FleetHelpers.OccupancySelectedClockMoments

theorem triple_expansion (x : ℝ) :
    (1 - x)^3 = 1 - 3*x + 3*x^2 - x^3 := by ring

theorem quadruple_expansion (x : ℝ) :
    (1 - x)^4 = 1 - 4*x + 6*x^2 - 4*x^3 + x^4 := by ring

theorem triple_directed (m1 m2 m3 u1 l2 u3 : ℝ)
    (h1 : m1 ≤ u1) (h2 : l2 ≤ m2) (h3 : m3 ≤ u3) :
    1 - 3*u1 + 3*l2 - u3 ≤ 1 - 3*m1 + 3*m2 - m3 := by linarith

theorem quadruple_directed (m1 m2 m3 m4 u1 l2 u3 l4 : ℝ)
    (h1 : m1 ≤ u1) (h2 : l2 ≤ m2) (h3 : m3 ≤ u3) (h4 : l4 ≤ m4) :
    1 - 4*u1 + 6*l2 - 4*u3 + l4 ≤ 1 - 4*m1 + 6*m2 - 4*m3 + m4 := by linarith

theorem exact_rank14_gain :
    (999165554029858662892029911663 : ℚ) / 10^30 <
      999165554029858662892060178730 / 10^30 := by norm_num

end FleetHelpers.OccupancySelectedClockMoments
