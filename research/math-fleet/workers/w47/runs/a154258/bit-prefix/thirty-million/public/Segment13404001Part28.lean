module

public import Segment13404001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B13404001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check28 : (divisorPage 28).all (testPrime flags 13349696 154304) = true := by
  rw [trial_eq28]
  decide +kernel
end A154258.SegmentedPrimeCover.B13404001
