import Mathlib

/-! Scalar likelihood debt from the all-retentions price cap.
The geometric interpretation is in the W58 adaptive retention bridge. -/

namespace MathFleet.W58.TranscriptLikelihoodDebt

/-- Choosing the graph-specific retention probability gives the
triangular likelihood bound with the full one-sided price debt. -/
theorem triangular_pointwise (u w theta alpha : ℝ)
    (hw : 0 ≤ w) (ha : alpha = 1 + theta - 2 * u + w)
    (hcap : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      u * t - w * t ^ 2 ≤ (1 + theta) / 4) :
    (w - 1) ^ 2 / (w + 1) ≤ theta * (w - 1) + 2 * alpha := by
  have hd : 0 < w + 1 := by linarith
  have ht0 : 0 ≤ 1 / (w + 1) := div_nonneg zero_le_one hd.le
  have ht1 : 1 / (w + 1) ≤ 1 := (div_le_iff₀ hd).2 (by linarith)
  have hm : 1 / (w + 1) * (w + 1) = 1 :=
    div_mul_cancel₀ _ (ne_of_gt hd)
  have he : (u * (1 / (w + 1)) - w * (1 / (w + 1)) ^ 2) * (w + 1) ^ 2 =
      u * (w + 1) - w := by
    calc
      _ = u * (1 / (w + 1) * (w + 1)) * (w + 1) -
          w * (1 / (w + 1) * (w + 1)) ^ 2 := by ring
      _ = _ := by
        rw [hm]
        ring
  have hs := mul_le_mul_of_nonneg_right (hcap _ ht0 ht1) (sq_nonneg (w + 1))
  rw [he] at hs
  apply (div_le_iff₀ hd).2
  rw [ha]
  nlinarith only [hs]

/-- Restoring queried vacancy mass costs at most that mass in the
triangular divergence. -/
theorem triangular_add (w s : ℝ) (hw : 0 ≤ w) (hs : 0 ≤ s) :
    (w + s - 1) ^ 2 / (w + s + 1) ≤ (w - 1) ^ 2 / (w + 1) + s := by
  have he (x : ℝ) (hx : 0 ≤ x) :
      (x - 1) ^ 2 / (x + 1) = x - 3 + 4 / (x + 1) := by
    have hd : 0 < x + 1 := by linarith
    have hm : 4 / (x + 1) * (x + 1) = 4 :=
      div_mul_cancel₀ _ (ne_of_gt hd)
    apply (div_eq_iff (ne_of_gt hd)).2
    calc
      (x - 1) ^ 2 = (x - 3) * (x + 1) + 4 := by ring
      _ = (x - 3 + 4 / (x + 1)) * (x + 1) := by rw [add_mul, hm]
  have hd : 0 < w + 1 := by linarith
  have he' : 0 < w + s + 1 := by linarith
  have hf : 4 / (w + s + 1) ≤ 4 / (w + 1) :=
    (div_le_div_iff₀ he' hd).2 (by linarith)
  rw [he (w + s) (add_nonneg hw hs), he w hw]
  linarith

#print axioms triangular_pointwise
#print axioms triangular_add

end MathFleet.W58.TranscriptLikelihoodDebt
