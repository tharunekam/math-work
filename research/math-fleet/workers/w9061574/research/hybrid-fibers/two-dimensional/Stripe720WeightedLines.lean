import Mathlib

namespace Erdos203Work.WeightedLines

/-- A projected prime-square line excludes at least one of the `q` remaining
lifts over each newly visited field point. The upper budget may vary by point. -/
theorem weighted_survival {ι : Type*} [Fintype ι]
    (exactHit projected : ι → Prop) [DecidablePred exactHit] [DecidablePred projected]
    (weight survival : ι → ℚ) (q : ℚ)
    (weight_nonneg : ∀ z, 0 ≤ weight z)
    (miss_exact : ∀ z, exactHit z → survival z = 0)
    (lift_bound : ∀ z, ¬ exactHit z → projected z → survival z ≤ q - 1)
    (unit_bound : ∀ z, survival z ≤ q) :
    (∑ z, survival z * weight z) ≤
      ∑ z, (if exactHit z then 0 else if projected z then q - 1 else q) * weight z := by
  apply Finset.sum_le_sum
  intro z _
  apply mul_le_mul_of_nonneg_right _ (weight_nonneg z)
  by_cases he : exactHit z
  · simp [he, miss_exact z he]
  · by_cases hp : projected z
    · simpa [he, hp] using lift_bound z he hp
    · simpa [he, hp] using unit_bound z

/-- At a point lying on `d+1` concurrent lines, the linewise weighted sum
overcounts the point by exactly `d` copies of its weight. -/
theorem concurrency_correction (w d : ℚ) : (d + 1) * w - d * w = w := by ring

end Erdos203Work.WeightedLines
