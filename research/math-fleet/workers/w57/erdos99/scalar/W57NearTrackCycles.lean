import Mathlib

namespace W57.NearTrackCycles

theorem mantel_from_moments (T R : ℝ) (hR : 0 ≤ R)
    (h : 4 * R ^ 2 ≤ T ^ 2 * R) : 4 * R ≤ T ^ 2 := by
  rcases eq_or_lt_of_le hR with hzero | hpos
  · rw [← hzero]
    nlinarith [sq_nonneg T]
  · by_contra! hbad
    have hh := mul_lt_mul_of_pos_right hbad hpos
    nlinarith

theorem defect_mantel (T R B : ℝ) (hT : 0 ≤ T) (hB : 2 * T ≤ B)
    (hR : 4 * R ≤ T ^ 2) : 16 * R ≤ B ^ 2 := by
  have h0 : 0 ≤ B := by linarith
  have hsq : (2 * T) * (2 * T) ≤ B * B :=
    mul_le_mul hB hB (by linarith) h0
  nlinarith

theorem derivative_margin (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 21/20) :
    25/36 < 1 - x ^ 2 / 4 := by
  have hx2 : x*x ≤ (21/20 : ℝ)*(21/20) :=
    mul_le_mul hx hx hx0 (by norm_num)
  nlinarith

theorem positive_integer_excess (z : ℤ) (a E : ℝ) (ha : 0 < a)
    (hE : 0 < E) (h : E = (z : ℝ) * a) : a ≤ E := by
  have hz : 0 < z := by
    by_contra! hn
    have hn' : (z : ℝ) ≤ 0 := by exact_mod_cast hn
    have hprod := mul_nonpos_of_nonpos_of_nonneg hn' ha.le
    linarith
  have hz1 : (1 : ℤ) ≤ z := by omega
  have hz1' : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
  have hm := mul_le_mul_of_nonneg_right hz1' ha.le
  linarith

theorem cycle_length (D k E : ℝ) (hD : 0 < D)
    (hmin : Real.pi / 3 ≤ E) (hmax : E * D < (48/5) * k) :
    5 * Real.pi * D / 144 < k := by
  have hm := mul_le_mul_of_nonneg_right hmin hD.le
  linarith

theorem cycle_length_multiple_three (D k E : ℝ) (hD : 0 < D)
    (hmin : Real.pi ≤ E) (hmax : E * D < (48/5) * k) :
    5 * Real.pi * D / 48 < k := by
  have hm := mul_le_mul_of_nonneg_right hmin hD.le
  linarith

theorem phase_unwrapped (a δ r s t : ℝ) (h : s = r + δ) :
    a + δ + t * ((-s) - (-r)) = a + (1-t)*δ := by
  rw [h]
  ring

theorem phase_wrapped (a δ r s t : ℝ) (h : s = r + δ - a) :
    a + δ + t * ((-s) - (-r)) = a + δ + t*(a-δ) := by
  rw [h]
  ring

theorem strict_compression (a δ t : ℝ) (hδ : 0 < δ)
    (ht : 0 < t) (ht1 : t < 1) :
    a < a + (1-t)*δ ∧ a + (1-t)*δ < a+δ := by
  have hp := mul_pos (sub_pos.mpr ht1) hδ
  have hq := mul_pos ht hδ
  constructor <;> nlinarith

end W57.NearTrackCycles
