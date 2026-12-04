import PatternCatalogIndex35Review

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

open OMA.S_oeis_a214294

namespace Packing35.PatternNormalizationReview
theorem pattern_transpose : ∀ i : PatternIndex,
    PhysicalSymmetryReview.mapTile PhysicalSymmetryReview.transposeCell (pattern i) =
      pattern (transposeIndex i) := by decide +kernel

#check pattern_transpose

#print axioms pattern_transpose

end Packing35.PatternNormalizationReview
