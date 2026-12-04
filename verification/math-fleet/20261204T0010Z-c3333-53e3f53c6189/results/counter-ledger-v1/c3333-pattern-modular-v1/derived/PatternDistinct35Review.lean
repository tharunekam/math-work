import PatternCatalogIndex35Review

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

open OMA.S_oeis_a214294

namespace Packing35.PatternNormalizationReview
/-- A finite fact about these three-cell sets, not about full packings. -/
theorem pattern_no_fixed : ∀ i : PatternIndex,
    PhysicalSymmetryReview.mapTile PhysicalSymmetryReview.transposeCell (pattern i) ≠
      pattern i := by decide +kernel

#check pattern_no_fixed

#print axioms pattern_no_fixed

end Packing35.PatternNormalizationReview
