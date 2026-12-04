import CornerSavedBlockerDataReview

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

namespace Packing35.CornerSavedBlockerReview

/-- Linear signed-row certificates for saved positions 332 through 497. -/
theorem saved_group2_certified :
    certifyRows (((savedRows.toList).drop 332).take 166) (((savedKinds.toList).drop 332).take 166) = true := by
  decide +kernel

#print axioms saved_group2_certified
end Packing35.CornerSavedBlockerReview
