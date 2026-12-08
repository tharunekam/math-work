module

public import Segment23204001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B23204001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check22 : (divisorPage 22).all (testPrime flags 23108240 195760) = true := by
  rw [trial_eq22]
  decide +kernel
theorem check23 : (divisorPage 23).all (testPrime flags 23108240 195760) = true := by
  rw [trial_eq23]
  decide +kernel
end A154258.SegmentedPrimeCover.B23204001
