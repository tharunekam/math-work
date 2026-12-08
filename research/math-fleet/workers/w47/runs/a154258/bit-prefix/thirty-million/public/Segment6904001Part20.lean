module

public import Segment6904001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B6904001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check20 : (divisorPage 20).all (testPrime flags 6849656 154344) = true := by
  rw [trial_eq20]
  decide +kernel
end A154258.SegmentedPrimeCover.B6904001
