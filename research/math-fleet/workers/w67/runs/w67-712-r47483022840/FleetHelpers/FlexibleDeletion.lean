import Mathlib

namespace FleetHelpers.FlexibleDeletion

theorem fractional_cover {f x y : ℝ} (hf : 0 ≤ f) (h : 1 ≤ x+y) :
    f ≤ x*f+y*f := by
  nlinarith only [mul_nonneg hf (show 0 ≤ x+y-1 by linarith)]

theorem overlap_difference {p q c shared : ℝ} (hc : 0 ≤ c)
    (hp : p ≤ c+shared) (hq : shared ≤ q) :
    max (p-q) 0 ≤ c := by exact max_le (by linarith) hc

theorem degree_repair {w cap rest upper : ℝ} (hw : 0 ≤ w) (hc : w ≤ cap)
    (hr : 0 ≤ rest) (hu : rest ≤ upper) : w*rest ≤ cap*upper := by
  exact mul_le_mul hc hu hr (by linarith)

theorem priced_choice {keep drop cost : ℝ} (hk : cost ≤ keep) (hd : cost ≤ drop) :
    cost ≤ min keep drop := le_min hk hd

theorem retained_zero {u p : ℝ} (hp : 0 ≤ p) (h : 1 ≤ u-p) :
    (max (1-u+p) 0)^2-(max (1-u) 0)^2=0 := by
  rw [max_eq_right (by linarith : 1-u+p ≤ 0),max_eq_right (by linarith : 1-u ≤ 0)]
  norm_num

end FleetHelpers.FlexibleDeletion
