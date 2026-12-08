module

public import Segment17504001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B17504001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check24 : (divisorPage 24).all (testPrime flags 17307552 296448) = true := by
  rw [trial_eq24]
  decide +kernel
theorem check25 : (divisorPage 25).all (testPrime flags 17307552 296448) = true := by
  rw [trial_eq25]
  decide +kernel
end A154258.SegmentedPrimeCover.B17504001
