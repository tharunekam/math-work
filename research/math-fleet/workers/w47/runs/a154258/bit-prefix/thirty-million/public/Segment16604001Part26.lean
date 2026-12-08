module

public import Segment16604001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B16604001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check26 : (divisorPage 26).all (testPrime flags 16549704 154296) = true := by
  rw [trial_eq26]
  decide +kernel
end A154258.SegmentedPrimeCover.B16604001
