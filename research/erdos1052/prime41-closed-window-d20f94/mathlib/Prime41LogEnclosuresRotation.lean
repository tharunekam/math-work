import CertifiedLogRotation
import Prime41LogEnclosures
import Mathlib.Tactic.Ring

/-! Transfer the finite integral rotation certificate to the actual real Euler interval. -/

set_option exponentiation.threshold 761

namespace Erdos1052.Prime41LogEnclosures
open CertifiedLogRotation

private theorem log_two_pos' : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- Even after scaling by `10^30`, the logarithm of the lower endpoint exceeds −1. -/
theorem lower_endpoint_log :
    -1 < (S : ℝ) * binaryLog (1 - 1 / (2:ℝ)^761) := by
  have lo := Real.one_sub_inv_le_log_of_pos
    (show 0 < 1 - 1 / (2:ℝ)^761 by norm_num)
  have two := Real.one_sub_inv_le_log_of_pos (show 0 < (2:ℝ) by norm_num)
  have scaled := mul_le_mul_of_nonneg_left lo (show 0 ≤ (S:ℝ) by norm_num [S])
  have strict : -(1 / 2 : ℝ) < (S:ℝ) * (1 - (1 - 1 / (2:ℝ)^761)⁻¹) := by
    norm_num [S]
  have half : (1/2 : ℝ) ≤ Real.log 2 := by norm_num at two ⊢; linarith
  unfold binaryLog
  rw [← mul_div_assoc]
  apply (lt_div_iff₀ log_two_pos').2
  linarith only [half, strict, scaled]

private theorem scaled_window {x:ℝ}
    (hlo : 1 - 1 / (2:ℝ)^761 ≤ x) (hhi : x ≤ 100006 / 100000) :
    -1 < (S:ℝ) * binaryLog x ∧ (S:ℝ) * binaryLog x < (W:ℝ) + 1 := by
  have lowerPos : 0 < 1 - 1 / (2:ℝ)^761 := by norm_num
  have monotone {a b:ℝ} (ha : 0 < a) (hab : a ≤ b) :
      (S:ℝ) * binaryLog a ≤ (S:ℝ) * binaryLog b :=
    mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Real.log_le_log ha hab) log_two_pos'.le)
      (by norm_num [S])
  exact ⟨lower_endpoint_log.trans_le (monotone lowerPos hlo),
    (monotone (lowerPos.trans_le hlo) hhi).trans_lt cell_cap.2⟩

private theorem orbit_excluded {v : ℕ} {offset u : ℤ} {b x : ℝ}
    (harith : AvoidsCap offset v)
    (hofflo : (offset:ℝ) ≤ (S:ℝ)*b) (hoffhi : (S:ℝ)*b ≤ (offset:ℝ)+1)
    (hlog : binaryLog x = b + (v:ℝ) * binaryLog (41/32) - (u:ℝ)) :
    ¬ (1 - 1 / (2:ℝ)^761 ≤ x ∧ x ≤ 100006/100000) := by
  rintro ⟨low,high⟩
  obtain ⟨hl,hu⟩ := scaled_window low high
  rw [hlog] at hl hu
  have vnonneg : (0:ℝ) ≤ v := Nat.cast_nonneg v
  have vlo := mul_le_mul_of_nonneg_left cell_41.1.le vnonneg
  have vhi := mul_le_mul_of_nonneg_left cell_41.2.le vnonneg
  apply harith u
  have le1 : -((v:ℝ)+2) ≤ (offset:ℝ)+(L:ℝ)*v-(S:ℝ)*u := by
    ring_nf at hl hoffhi vhi ⊢
    linarith only [hl, hoffhi, vhi]
  have le2 : (offset:ℝ)+(L:ℝ)*v-(S:ℝ)*u ≤ (W:ℝ)+1 := by
    ring_nf at hu hofflo vlo ⊢
    linarith only [hu, hofflo, vlo]
  constructor
  · exact_mod_cast le1
  · apply (Int.cast_le (R := ℝ)).mp
    push_cast
    simpa only [cap, step, scale, S, L, W, Nat.cast_ofNat, Int.cast_ofNat] using le2

private theorem blog_mul {a b:ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    binaryLog (a*b) = binaryLog a + binaryLog b := by
  simp only [binaryLog, Real.log_mul ha hb, add_div]

private theorem blog_realpow (a:ℝ) (v:ℕ) : binaryLog (a^v) = (v:ℝ)*binaryLog a := by
  simp only [binaryLog, Real.log_pow, mul_div_assoc]

private theorem blog_zpow_two (j:ℤ) : binaryLog ((2:ℝ)^j) = (j:ℝ) := by
  simp [binaryLog, Real.log_zpow, log_two_pos'.ne']

private theorem blog_41 : binaryLog 41 = binaryLog (41/32) + 5 := by
  have hf := blog_zpow_two (5:ℤ)
  norm_num at hf
  have h := blog_mul (a := 41/32) (b := 32) (by norm_num) (by norm_num)
  norm_num at h
  linarith

private theorem blog_5 : binaryLog 5 = binaryLog (5/4) + 2 := by
  have hf := blog_zpow_two (2:ℤ)
  norm_num at hf
  have h := blog_mul (a := 5/4) (b := 4) (by norm_num) (by norm_num)
  norm_num at h
  linarith

/-- Every integer dyadic shift of `41^v` misses the closed Euler interval. -/
theorem unshifted_euler_exclusion (v:ℕ) (j:ℤ) (hv : 1 ≤ v) (ht : v < 1047649) :
    ¬ (1 - 1 / (2:ℝ)^761 ≤ (2:ℝ)^j * (41:ℝ)^v ∧
       (2:ℝ)^j * (41:ℝ)^v ≤ 100006/100000) := by
  apply orbit_excluded (offset := 0) (b := 0) (v := v) (u := -j-5*v)
    (unshifted_avoids (by exact_mod_cast hv) (by exact_mod_cast ht)) (by simp) (by simp)
  rw [blog_mul (a := (2:ℝ)^j) (b := (41:ℝ)^v)
    (zpow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)),
    blog_zpow_two, blog_realpow, blog_41]
  push_cast
  ring

/-- Every integer dyadic shift of `5 * 41^v` misses the closed Euler interval. -/
theorem shifted_euler_exclusion (v:ℕ) (j:ℤ) (ht : v < 806816) :
    ¬ (1 - 1 / (2:ℝ)^761 ≤ (2:ℝ)^j * (5 * (41:ℝ)^v) ∧
       (2:ℝ)^j * (5 * (41:ℝ)^v) ≤ 100006/100000) := by
  apply orbit_excluded (offset := shift) (b := binaryLog (5/4)) (v := v) (u := -j-2-5*v)
    (shifted_avoids (by exact_mod_cast Nat.zero_le v) (by exact_mod_cast ht))
  · exact_mod_cast cell_5.1.le
  · exact_mod_cast cell_5.2.le
  · rw [blog_mul (a := (2:ℝ)^j) (b := 5*(41:ℝ)^v)
      (zpow_ne_zero _ (by norm_num)) (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))),
      blog_mul (a := 5) (b := (41:ℝ)^v) (by norm_num) (pow_ne_zero _ (by norm_num)), blog_zpow_two, blog_realpow, blog_41, blog_5]
    push_cast
    ring

#print axioms lower_endpoint_log
#print axioms unshifted_euler_exclusion
#print axioms shifted_euler_exclusion
end Erdos1052.Prime41LogEnclosures
