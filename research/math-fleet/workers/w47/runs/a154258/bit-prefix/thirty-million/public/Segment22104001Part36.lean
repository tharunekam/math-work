module

public import Segment22104001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B22104001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check36 : (divisorPage 36).all (testPrime flags 22049704 154296) = true := by
  rw [trial_eq36]
  decide +kernel
end A154258.SegmentedPrimeCover.B22104001
