module

public import Segment17504001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B17504001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check14 : (divisorPage 14).all (testPrime flags 17307552 296448) = true := by
  rw [trial_eq14]
  decide +kernel
theorem check15 : (divisorPage 15).all (testPrime flags 17307552 296448) = true := by
  rw [trial_eq15]
  decide +kernel
end A154258.SegmentedPrimeCover.B17504001
