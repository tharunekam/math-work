module

public import Segment13604001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B13604001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check28 : (divisorPage 28).all (testPrime flags 13583256 120744) = true := by
  rw [trial_eq28]
  decide +kernel
end A154258.SegmentedPrimeCover.B13604001
