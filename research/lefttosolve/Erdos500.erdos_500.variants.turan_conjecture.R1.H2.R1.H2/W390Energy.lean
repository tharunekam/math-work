import Mathlib

/-! # A quantitative energy increment for bounded functions on a finite set -/

namespace W390Energy

variable {X : Type*} [Fintype X]

def energy (F G : X → ℝ) : ℝ := ∑ x, (F x - G x) ^ 2

def correlation (F G T : X → ℝ) : ℝ := ∑ x, T x * (F x - G x)

def clip (r : ℝ) : ℝ := max (-1) (min 1 r)

theorem clip_bounded (r : ℝ) : |clip r| ≤ 1 := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clip_loss_le {y : ℝ} (hy : |y| ≤ 1) (r : ℝ) :
    (y - clip r) ^ 2 ≤ (y - r) ^ 2 := by
  obtain ⟨hylo, hyhi⟩ := abs_le.mp hy
  by_cases hlo : r ≤ -1
  · rw [clip, min_eq_right (by linarith), max_eq_left hlo]
    nlinarith [mul_nonneg (show 0 ≤ -1 - r by linarith)
      (show 0 ≤ 2 * y + 1 - r by linarith)]
  by_cases hhi : 1 ≤ r
  · rw [clip, min_eq_left hhi, max_eq_right (by norm_num)]
    nlinarith [mul_nonneg (show 0 ≤ r - 1 by linarith)
      (show 0 ≤ r + 1 - 2 * y by linarith)]
  · rw [clip, min_eq_right (by linarith), max_eq_right (by linarith)]

theorem square_mass_le_card (T : X → ℝ) (h : ∀ x, |T x| ≤ 1) :
    ∑ x, (T x) ^ 2 ≤ (Fintype.card X : ℝ) := by
  calc
    ∑ x, (T x) ^ 2 ≤ ∑ _x : X, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro x _
      obtain ⟨hl, hu⟩ := abs_le.mp (h x)
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1 + T x by linarith)]
    _ = _ := by simp

theorem energy_update (F G T : X → ℝ) (s : ℝ) :
    energy F (fun x => G x + s * T x) =
      energy F G - 2 * s * correlation F G T + s ^ 2 * ∑ x, (T x) ^ 2 := by
  unfold energy correlation
  calc
    ∑ x, (F x - (G x + s * T x)) ^ 2 =
        ∑ x, ((F x - G x) ^ 2 - 2 * s * (T x * (F x - G x)) + s ^ 2 * (T x) ^ 2) := by
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

/-- A test of normalized correlation at least ε yields a bounded predictor with
mean-square error decreased by at least ε². The theorem uses unnormalized sums. -/
theorem step_of_correlation (F G T : X → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hF : ∀ x, |F x| ≤ 1) (hT : ∀ x, |T x| ≤ 1)
    (hlarge : ε * (Fintype.card X : ℝ) ≤ |correlation F G T|) :
    ∃ s : ℝ, |s| = ε ∧ energy F (fun x => clip (G x + s * T x)) +
        ε ^ 2 * (Fintype.card X : ℝ) ≤ energy F G := by
  let s : ℝ := if 0 ≤ correlation F G T then ε else -ε
  have hs : |s| = ε := by
    by_cases h : 0 ≤ correlation F G T <;> simp [s, h, abs_of_nonneg hε]
  have hs2 : s ^ 2 = ε ^ 2 := by
    by_cases h : 0 ≤ correlation F G T <;> simp [s, h]
  have hsign : s * correlation F G T = ε * |correlation F G T| := by
    by_cases h : 0 ≤ correlation F G T
    · simp [s, h, abs_of_nonneg h]
    · simp [s, h, abs_of_neg (lt_of_not_ge h)]
  have hclip : energy F (fun x => clip (G x + s * T x)) ≤
      energy F (fun x => G x + s * T x) := by
    exact Finset.sum_le_sum (fun x _ => clip_loss_le (hF x) _)
  rw [energy_update, hs2] at hclip
  have hlinear := mul_le_mul_of_nonneg_left hlarge hε
  have hquad := mul_le_mul_of_nonneg_left (square_mass_le_card T hT) (sq_nonneg ε)
  refine ⟨s, hs, ?_⟩
  rw [← hsign] at hlinear
  linarith

end W390Energy
