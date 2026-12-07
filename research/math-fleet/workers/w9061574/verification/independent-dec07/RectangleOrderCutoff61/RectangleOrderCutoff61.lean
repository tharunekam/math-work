import Mathlib

namespace Erdos203Work.RectangleOrderCutoff61

theorem product_weight (x y : ℝ) :
    x * y ≤ (5 / 8 : ℝ) * x ^ 2 + (2 / 5 : ℝ) * y ^ 2 := by
  nlinarith [sq_nonneg (5 * x - 4 * y)]

theorem registered_margin :
    (547828272968357895447 : ℚ) / 737869762948382064640 +
      369517884537204205821 / 180778091922353605836800 = 912 / 1225 := by
  norm_num

theorem cutoff_shortfall :
    (547828272968357895447 : ℚ) / 737869762948382064640 < 912 / 1225 := by
  norm_num

end Erdos203Work.RectangleOrderCutoff61
