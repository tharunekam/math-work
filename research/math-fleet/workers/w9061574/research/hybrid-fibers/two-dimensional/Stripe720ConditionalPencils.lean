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
    have nonneg : 0 ≤ max (weight i - T) 0 := le_max_right _ _
    have bound : survive i * (weight i - T) ≤ max (weight i - T) 0 := calc
      _ ≤ survive i * max (weight i - T) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (hlo i)
      _ ≤ 1 * max (weight i - T) 0 :=
        mul_le_mul_of_nonneg_right (hhi i) nonneg
      _ = _ := one_mul _
    calc
      _ = T * survive i + survive i * (weight i - T) := by ring
      _ ≤ _ := add_le_add (le_refl (T * survive i)) bound
  calc
    (∑ i, survive i * weight i) ≤ ∑ i, (T * survive i + max (weight i - T) 0) :=
      Finset.sum_le_sum (fun i _ => point i)
    _ = T * (∑ i, survive i) + ∑ i, max (weight i - T) 0 := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ T * M + ∑ i, max (weight i - T) 0 :=
      add_le_add (mul_le_mul_of_nonneg_left budget hT) (le_refl _)

end Erdos203Work.ConditionalPencils
