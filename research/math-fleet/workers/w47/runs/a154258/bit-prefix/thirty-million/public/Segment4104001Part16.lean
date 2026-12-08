module

public import Segment4104001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B4104001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check16 : (divisorPage 16).all (testPrime flags 4083208 120792) = true := by
  rw [trial_eq16]
  decide +kernel
end A154258.SegmentedPrimeCover.B4104001
