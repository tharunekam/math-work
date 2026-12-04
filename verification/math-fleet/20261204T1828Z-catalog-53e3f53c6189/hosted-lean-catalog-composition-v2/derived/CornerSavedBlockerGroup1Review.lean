import CornerSavedBlockerDataReview

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

namespace Packing35.CornerSavedBlockerReview

/-- Linear signed-row certificates for saved positions 166 through 331. -/
theorem saved_group1_certified :
    certifyRows (((savedRows.toList).drop 166).take 166) (((savedKinds.toList).drop 166).take 166) = true := by
  decide +kernel

#print axioms saved_group1_certified
end Packing35.CornerSavedBlockerReview
