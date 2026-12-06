import W390SharpParameters

namespace W390LandmarkDecay

/-- Number of half-decay blocks needed to reach error ε/128. -/
noncomputable def repetitions (ε : ℝ) : ℕ := Nat.clog 2 ⌈128 / ε⌉₊

/-- Each block has enough samples to halve the error at radius ε/256. -/
noncomputable def sampleSize (ε : ℝ) : ℕ :=
  W390SharpParameters.blockWidth (ε / 256) * repetitions ε

theorem half_pow_repetitions {ε : ℝ} (hε : 0 < ε) :
    (1 / 2 : ℝ) ^ repetitions ε ≤ ε / 128 := by
  have hnat : ⌈128 / ε⌉₊ ≤ 2 ^ repetitions ε :=
    Nat.le_pow_clog (by decide : 1 < 2) _
  have hcast : (⌈128 / ε⌉₊ : ℝ) ≤ (2 : ℝ) ^ repetitions ε := by
    exact_mod_cast hnat
  have hscale : (128 : ℝ) ≤ (2 : ℝ) ^ repetitions ε * ε :=
    (div_le_iff₀ hε).mp ((Nat.le_ceil (128 / ε)).trans hcast)
  rw [div_pow, one_pow]
  apply (div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) _)).mpr
  linarith only [hscale]

theorem repetitions_pos {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    0 < repetitions ε := by
  by_contra hz
  have hzero : repetitions ε = 0 := by omega
  have h := half_pow_repetitions hε
  rw [hzero, pow_zero] at h
  linarith only [h, hε1]

/-- Explicit landmarks work uniformly for every tolerance between zero and one. -/
theorem sample_decay {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    0 < sampleSize ε ∧ (1 - ε / 256) ^ sampleSize ε ≤ ε / 128 ∧ ε / 128 < ε / 64 := by
  have hγ : 0 < ε / 256 := by positivity
  have hγ1 : ε / 256 ≤ 1 := by linarith only [hε1]
  have hblock := W390BinaryDecay.half_decay hγ.le hγ1
    (W390SharpParameters.blockWidth (ε / 256)) (W390SharpParameters.blockWidth_mul hγ)
  refine ⟨Nat.mul_pos (W390SharpParameters.blockWidth_pos hγ) (repetitions_pos hε hε1),
    ?_, by linarith only [hε]⟩
  rw [sampleSize, pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr hγ1) _) hblock
    (repetitions ε)).trans (half_pow_repetitions hε)

/-- A quantitative size bound for the explicit choice, with the logarithmic
number of blocks left visible. -/
theorem sampleSize_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (sampleSize ε : ℝ) ≤ (512 / ε) * (repetitions ε : ℝ) := by
  have hγ : 0 < ε / 256 := by positivity
  have hγ1 : ε / 256 ≤ 1 := by linarith only [hε1]
  have hB := (le_div_iff₀ hγ).mp (W390SharpParameters.blockWidth_le hγ hγ1)
  have hwidth : (W390SharpParameters.blockWidth (ε / 256) : ℝ) ≤ 512 / ε := by
    apply (le_div_iff₀ hε).mpr
    linarith only [hB]
  rw [sampleSize, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right hwidth (Nat.cast_nonneg _)

end W390LandmarkDecay
