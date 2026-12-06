import Mathlib.Tactic

namespace W122.RecenteredSeeds

theorem square_pair (a h k : ℤ) (hc : h ^ 2 - (a + 2) * h * k + k ^ 2 = 1) :
    1 + a * (h * k) = (h - k) ^ 2 ∧
    1 + 4 * (a * h ^ 2 + 1) * (h * k) = (2 * h * (h - k) - 1) ^ 2 := by
  constructor
  · linear_combination -hc
  · linear_combination -(4 * h ^ 2) * hc

theorem preceding_pair (a h k : ℤ) (hc : h ^ 2 - (a + 2) * h * k + k ^ 2 = 1) :
    1 + a * (h * ((a + 2) * h - k)) = (h - k + a * h) ^ 2 ∧
    h ^ 2 + (h * k) * (h * ((a + 2) * h - k)) = h ^ 4 := by
  constructor
  · linear_combination -hc
  · linear_combination -(h ^ 2) * hc

theorem lucas_step (a h k : ℤ) (hc : h ^ 2 - (a + 2) * h * k + k ^ 2 = 1) :
    ((a + 2) * h - k) ^ 2 - (a + 2) * ((a + 2) * h - k) * h + h ^ 2 = 1 := by
  linear_combination hc

end W122.RecenteredSeeds
