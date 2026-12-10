import Mathlib

namespace FleetHelpers.OccupancyModularInterval

/-- Two integers in a certified interval of width smaller than a modulus
cannot differ by a nonzero multiple of that modulus. -/
theorem interval_unique (l u p x y k : ℤ)
    (hx₁ : l ≤ x) (hx₂ : x ≤ u) (hy₁ : l ≤ y) (hy₂ : y ≤ u)
    (hp : u - l < p) (he : y = x + p * k) : x = y := by
  have hp0 : 0 ≤ p := by omega
  by_cases hk : k = 0
  · simp [hk] at he
    exact he.symm
  · rcases lt_or_gt_of_ne hk with h | h
    · have hk1 : 0 ≤ -1 - k := by omega
      have hmul := mul_nonneg hp0 hk1
      have hbound : p * k ≤ -p := by nlinarith only [hmul]
      omega
    · have hk1 : 0 ≤ k - 1 := by omega
      have hmul := mul_nonneg hp0 hk1
      have hbound : p ≤ p * k := by nlinarith only [hmul]
      omega

/-- The interval's left endpoint plus an admissible residue is in the interval
when the residue is bounded by the certified width. -/
theorem translate_residue (l u r : ℤ) (hr : 0 ≤ r)
    (hw : r ≤ u - l) : l ≤ l + r ∧ l + r ≤ u := by
  constructor <;> omega

/-- A count-state product with a vanishing required factor contributes zero. -/
theorem prune_zero_factor (a b c : ℚ) (h : b = 0) : a * b * c = 0 := by
  simp [h]

/-- A count-state product with a unit required factor is unchanged. -/
theorem prune_unit_factor (a b c : ℚ) (h : b = 1) : a * b * c = a * c := by
  simp [h]

end FleetHelpers.OccupancyModularInterval
