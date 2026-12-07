import Mathlib

namespace W101.PairCoalescence

/-- All other row contributions are even. The two exceptional row indicators
therefore agree whenever they take values in {0,1}. -/
theorem same_row_indicator (whole pairs left right : ℕ)
    (hl : left ≤ 1) (hr : right ≤ 1) (balance : 2*pairs+left+right = 2*whole) :
    left = right := by omega

/-- Equality in every occupied unit row identifies the start of a positive band. -/
theorem same_band_start (left right height : ℕ) (h : 0 < height)
    (rows : ∀ j, (left ≤ j ∧ j < left+height) ↔ (right ≤ j ∧ j < right+height)) :
    left = right := by
  have a := ((rows left).mp ⟨le_rfl, by omega⟩).1
  have b := ((rows right).mpr ⟨le_rfl, by omega⟩).1
  omega

#print axioms same_row_indicator
#print axioms same_band_start

end W101.PairCoalescence
