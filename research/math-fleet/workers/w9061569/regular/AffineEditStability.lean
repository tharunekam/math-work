import Mathlib

namespace Erdos552

/-- Scalar endgame of the affine loop-witness packing argument. -/
theorem affine_edit_small_high (k h t b : ℝ)
    (hk : 0 < k) (hh : 0 ≤ h) (ht : k ≤ t) (hb : 0 ≤ b)
    (hhigh : b * k ≤ 32 * t) (hsmall : b ≤ k / 2)
    (hpair : (k - b)^2 ≤ b * (k + 2*t + k*h)) :
    k^3 ≤ 128 * (h+3) * t^2 := by
  have ht0 : 0 ≤ t := le_trans hk.le ht
  have hs : k^2 / 4 ≤ (k-b)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hsmall) (show 0 ≤ 3*k/2-b by linarith)]
  have hm : k+2*t+k*h ≤ (h+3)*t := by
    nlinarith [mul_nonneg hh (sub_nonneg.mpr ht)]
  have hz : 0 ≤ (h+3)*t := mul_nonneg (by linarith) ht0
  calc
    k^3 = 4*k*(k^2/4) := by ring
    _ ≤ 4*k*(k-b)^2 := mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ 4*k*(b*(k+2*t+k*h)) := mul_le_mul_of_nonneg_left hpair (by positivity)
    _ ≤ 4*k*(b*((h+3)*t)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hb) (by positivity)
    _ = 4*((b*k)*((h+3)*t)) := by ring
    _ ≤ 4*((32*t)*((h+3)*t)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hhigh hz) (by norm_num)
    _ = 128*(h+3)*t^2 := by ring

/-- The alternative with at least half the loop vertices in the high set. -/
theorem affine_edit_large_high (k h t b : ℝ)
    (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 ≤ t)
    (hhigh : b*k ≤ 32*t) (hlarge : k/2 ≤ b)
    (hsize : 32 ≤ k*(h+3)) : k^3 ≤ 128*(h+3)*t^2 := by
  have hs : k^2 ≤ 64*t := by
    nlinarith [mul_le_mul_of_nonneg_right hlarge hk.le]
  have hsq : k^4 ≤ 4096*t^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 64*t+k^2 by positivity)]
  have hprod := mul_le_mul_of_nonneg_right hsize (show 0 ≤ k^3 by positivity)
  have hprod2 := mul_le_mul_of_nonneg_left hsq (show 0 ≤ h+3 by linarith)
  nlinarith

end Erdos552

#print axioms Erdos552.affine_edit_small_high
#print axioms Erdos552.affine_edit_large_high
