module

public import Segment4204001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B4204001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check16 : (divisorPage 16).all (testPrime flags 4197168 106832) = true := by
  rw [trial_eq16]
  decide +kernel
end A154258.SegmentedPrimeCover.B4204001
