module

public import Segment10004001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B10004001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check24 : (divisorPage 24).all (testPrime flags 9996024 107976) = true := by
  rw [trial_eq24]
  decide +kernel
end A154258.SegmentedPrimeCover.B10004001
