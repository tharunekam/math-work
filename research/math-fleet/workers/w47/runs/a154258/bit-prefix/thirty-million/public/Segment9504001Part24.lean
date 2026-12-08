module

public import Segment9504001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B9504001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check24 : (divisorPage 24).all (testPrime flags 9483264 120736) = true := by
  rw [trial_eq24]
  decide +kernel
end A154258.SegmentedPrimeCover.B9504001
