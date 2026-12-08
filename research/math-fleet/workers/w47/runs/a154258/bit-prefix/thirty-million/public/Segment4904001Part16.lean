module

public import Segment4904001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B4904001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check16 : (divisorPage 16).all (testPrime flags 4849696 154304) = true := by
  rw [trial_eq16]
  decide +kernel
theorem check17 : (divisorPage 17).all (testPrime flags 4849696 154304) = true := by
  rw [trial_eq17]
  decide +kernel
end A154258.SegmentedPrimeCover.B4904001
