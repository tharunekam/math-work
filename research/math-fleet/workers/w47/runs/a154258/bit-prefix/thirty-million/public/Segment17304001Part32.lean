module

public import Segment17304001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B17304001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check32 : (divisorPage 32).all (testPrime flags 17249704 154296) = true := by
  rw [trial_eq32]
  decide +kernel
end A154258.SegmentedPrimeCover.B17304001
