module

public import Segment7104001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B7104001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check20 : (divisorPage 20).all (testPrime flags 7028800 175200) = true := by
  rw [trial_eq20]
  decide +kernel
end A154258.SegmentedPrimeCover.B7104001
