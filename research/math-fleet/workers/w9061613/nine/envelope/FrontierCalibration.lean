import FrontierChecks
namespace PentominoOrdinaryFrontier
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- Least populated nonempty bucket. It has three distinct states. -/
theorem calibrated_bucket : certifiedBucket 7773=true := by decide +kernel

/-- This bucket contains the empty initial state and twenty other states. -/
theorem initial_bucket : certifiedBucket 0=true := by decide +kernel

end PentominoOrdinaryFrontier
#print axioms PentominoOrdinaryFrontier.calibrated_bucket
#print axioms PentominoOrdinaryFrontier.initial_bucket
