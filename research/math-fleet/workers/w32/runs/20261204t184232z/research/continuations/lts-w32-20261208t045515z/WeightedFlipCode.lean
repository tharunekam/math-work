import Mathlib

namespace Fleet661

-- Arithmetic interface only, not the entire Gaussian support-code proof.
theorem weighted_flip_loss (W O C H : ℝ)
    (hC : 2*C ≤ W-O) (hH : H ≤ O) :
    2*(C+H) ≤ W+O := by linarith

theorem weighted_flip_incidence_loss (W O C H U : ℝ)
    (hC : 2*C ≤ W-O) (hH : H ≤ O) (hO : O ≤ U) :
    2*(C+H) ≤ W+U := by linarith

theorem weighted_flip_fully_variable_loss (W O C H : ℝ)
    (hC : 2*C ≤ W-O) (hH : 2*H ≤ O) :
    2*(C+H) ≤ W := by linarith

end Fleet661
