import CornerSavedBlockerDataReview

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

namespace Packing35.CornerSavedBlockerReview

/-- Linear signed-row certificates for saved positions 0 through 165. -/
theorem saved_group0_certified :
    certifyRows (savedRows.toList.take 166) (savedKinds.toList.take 166) = true := by
  decide +kernel

#print axioms saved_group0_certified
end Packing35.CornerSavedBlockerReview
