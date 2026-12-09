import Mathlib

noncomputable section

namespace WastlundRankFourMobius

/-- Disk automorphism taking `1/2` to zero. -/
def diskMap (v : ℂ) : ℂ := (2 * v - 1) / (2 - v)

theorem denominator_ne_zero {v : ℂ} (hv : ‖v‖ ≤ 1) : 2 - v ≠ 0 := by
  intro he
  have h : v = 2 := (sub_eq_zero.mp he).symm
  rw [h] at hv
  norm_num at hv

theorem diskMap_norm_le {v : ℂ} (hv : ‖v‖ ≤ 1) : ‖diskMap v‖ ≤ 1 := by
  have hs : ‖v‖ ^ 2 ≤ 1 := by
    simpa using (sq_le_sq₀ (norm_nonneg v) (show (0 : ℝ) ≤ 1 by norm_num)).mpr hv
  have hid : ‖2 - v‖ ^ 2 - ‖2 * v - 1‖ ^ 2 = 3 * (1 - ‖v‖ ^ 2) := by
    norm_num [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im] <;> ring
  have hsq : ‖2 * v - 1‖ ^ 2 ≤ ‖2 - v‖ ^ 2 := by linarith
  rw [diskMap, norm_div, div_le_one (norm_pos_iff.mpr (denominator_ne_zero hv))]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

theorem inverse_denominator_ne_zero {v : ℂ} (hv : ‖v‖ ≤ 1) : 2 + diskMap v ≠ 0 := by
  have hd := denominator_ne_zero hv
  have hprod : (2 + diskMap v) * (2 - v) = 3 := by
    unfold diskMap
    field_simp [hd] <;> ring
  intro he
  rw [he, zero_mul] at hprod
  norm_num at hprod

theorem diskMap_identity {v : ℂ} (hv : ‖v‖ ≤ 1) :
    v * (2 + diskMap v) = 1 + 2 * diskMap v := by
  unfold diskMap
  field_simp [denominator_ne_zero hv] <;> ring

/-- Normalization of the physical rank-four argument at radius `43/40`. -/
def normalized (m n : ℝ) (z : ℂ) : ℂ := 160 * z / (43 * (m : ℂ) * (n : ℂ))

theorem normalized_norm_le {m n : ℝ} (hm : 0 < m) (hn : 0 < n) {z : ℂ}
    (hz : ‖z‖ ≤ (43 / 160 : ℝ) * m * n) : ‖normalized m n z‖ ≤ 1 := by
  have hd : 0 < 43 * m * n := by positivity
  have he : ‖normalized m n z‖ = 160 * ‖z‖ / (43 * m * n) := by
    norm_num [normalized, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hm, abs_of_pos hn]
  rw [he, div_le_one hd]
  nlinarith [hz]

/-- The closed physical disk maps to the closed unit disk and the two
arguments obey a polynomial identity with the denominators cleared. -/
theorem physical_disk {m n : ℝ} (hm : 0 < m) (hn : 0 < n) {z : ℂ}
    (hz : ‖z‖ ≤ (43 / 160 : ℝ) * m * n) :
    let v := normalized m n z
    let w := diskMap v
    ‖v‖ ≤ 1 ∧ ‖w‖ ≤ 1 ∧ 2 - v ≠ 0 ∧ 2 + w ≠ 0 ∧
      160 * z * (2 + w) = 43 * (m : ℂ) * (n : ℂ) * (1 + 2 * w) := by
  dsimp only
  have hv := normalized_norm_le hm hn hz
  refine ⟨hv, diskMap_norm_le hv, denominator_ne_zero hv, inverse_denominator_ne_zero hv, ?_⟩
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hscale : 43 * (m : ℂ) * (n : ℂ) * normalized m n z = 160 * z := by
    unfold normalized
    field_simp [hmc, hnc] <;> ring
  calc
    _ = (43 * (m : ℂ) * (n : ℂ) * normalized m n z) *
        (2 + diskMap (normalized m n z)) := by rw [hscale]
    _ = (43 * (m : ℂ) * (n : ℂ)) *
        (normalized m n z * (2 + diskMap (normalized m n z))) := mul_assoc _ _ _
    _ = _ := by rw [diskMap_identity hv]

end WastlundRankFourMobius
