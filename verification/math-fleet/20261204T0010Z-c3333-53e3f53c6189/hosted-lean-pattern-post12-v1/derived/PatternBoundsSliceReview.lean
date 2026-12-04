import PatternPrefixLReview

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

open OMA.S_oeis_a214294
open Packing35.PatternPrefixLReview

namespace Packing35.PatternBoundsSliceReview

theorem pattern_bounds : ∀ i : PatternIndex, ∀ p ∈ pattern i,
    p.1 < 17 ∧ p.2 < 17 := by decide +kernel

#check pattern_bounds

theorem pattern_inside (i : PatternIndex) :
    pattern i ⊆ PhysicalSymmetryReview.corner false false := by
  intro p member
  have bounds := pattern_bounds i p member
  apply Finset.mem_filter.mpr
  refine ⟨mem_board.mpr ⟨by omega, by omega⟩, ?_⟩
  simpa using bounds

#print axioms pattern_bounds
#print axioms pattern_inside

end Packing35.PatternBoundsSliceReview
