import Mathlib

namespace W68Erdos552.Spectral

/-- Recenter the sum of squared neighborhood counts using the order equation. -/
theorem cutVariance {n k r t sumSquares boundary : ℚ} (hn : 0 < n)
    (order : n = k * (k - 1) + 1 + r)
    (count : boundary = (r - k + 1) * t - t ^ 2 + sumSquares) :
    boundary = (r - k + 1) * t * (n - t) / n + (sumSquares - (k * t) ^ 2 / n) := by
  rw [count]
  field_simp [ne_of_gt hn]
  rw [order]
  ring

/-- Every cut with two or more vertices on each side exceeds the degree
when the degree and the cut satisfy the leave-variance inequality. -/
theorem strictNonsingletonCut {n k r t boundary : ℤ}
    (hk : 2 ≤ k) (hn : 9 ≤ n) (hr : 3 * k ≤ r)
    (ht : 2 ≤ t) (ht' : t ≤ n - 2)
    (variance : (r - k + 1) * t * (n - t) ≤ n * boundary) :
    r < boundary := by
  have hsize : 2 * (n - 2) ≤ t * (n - t) := by
    nlinarith [mul_nonneg (show 0 ≤ t - 2 by omega) (show 0 ≤ n - t - 2 by omega)]
  have scaled := mul_le_mul_of_nonneg_left hsize (show 0 ≤ r - k + 1 by omega)
  have gap : n * r < (r - k + 1) * (2 * (n - 2)) := by
    nlinarith [mul_nonneg (show 0 ≤ r - 3 * k by omega) (show 0 ≤ n - 4 by omega),
      mul_nonneg (show 0 ≤ k + 2 by omega) (show 0 ≤ n - 9 by omega)]
  by_contra! h
  have upper := mul_le_mul_of_nonneg_left h (show 0 ≤ n by omega)
  nlinarith only [variance, scaled, gap, upper]

end W68Erdos552.Spectral
