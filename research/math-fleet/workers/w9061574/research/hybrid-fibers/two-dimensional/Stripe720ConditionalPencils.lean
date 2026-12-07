import Mathlib

namespace Erdos203Work.ConditionalPencils

/-- A new set of directions removes a controlled proportion of the previous
misses when at least the common center was already protected. -/
theorem relative_loss {q t R : ℚ} (hR : R ≤ (q - 1) * (q + 1)) (ht : 0 ≤ t) :
    (R - t * (q - 1)) * (q + 1) ≤ R * (q + 1 - t) := by
  have h := mul_le_mul_of_nonneg_left hR ht
  nlinarith only [h]

/-- If no previous line was active, the new pencil also protects the center. -/
theorem first_pencil_loss {q t : ℚ} (ht : t ≤ q + 1) :
    (q ^ 2 - (1 + t * (q - 1))) * (q + 1) ≤ q ^ 2 * (q + 1 - t) := by
  nlinarith only [ht]

/-- Fractional survival at each field point is at most one. Thresholding
the attenuation weights bounds the surviving weighted sum using only the
total survival budget. Taking a threshold at the next descending weight
recovers the exact fractional-quantile bound. -/
theorem weighted_threshold {ι : Type*} [Fintype ι] (survive weight : ι → ℚ)
    (T M : ℚ) (hT : 0 ≤ T) (hlo : ∀ i, 0 ≤ survive i)
    (hhi : ∀ i, survive i ≤ 1) (budget : (∑ i, survive i) ≤ M) :
    (∑ i, survive i * weight i) ≤ T * M + ∑ i, max (weight i - T) 0 := by
  have point (i : ι) :
      survive i * weight i ≤ T * survive i + max (weight i - T) 0 := by
    by_cases h : weight i ≤ T
    · rw [max_eq_right (sub_nonpos.mpr h), add_zero, mul_comm T]
      exact mul_le_mul_of_nonneg_left h (hlo i)
    · have hp : 0 ≤ weight i - T := sub_nonneg.mpr (le_of_lt (lt_of_not_ge h))
      rw [max_eq_left hp]
      have hu := mul_le_mul_of_nonneg_right (hhi i) hp
      nlinarith only [hu]
  calc
    (∑ i, survive i * weight i) ≤ ∑ i, (T * survive i + max (weight i - T) 0) :=
      Finset.sum_le_sum (fun i _ => point i)
    _ = T * (∑ i, survive i) + ∑ i, max (weight i - T) 0 := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ T * M + ∑ i, max (weight i - T) 0 :=
      add_le_add_right (mul_le_mul_of_nonneg_left budget hT) _

end Erdos203Work.ConditionalPencils
