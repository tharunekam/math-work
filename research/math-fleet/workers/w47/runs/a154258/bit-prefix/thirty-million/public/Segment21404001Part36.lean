module

public import Segment21404001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B21404001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check36 : (divisorPage 36).all (testPrime flags 21383264 120736) = true := by
  rw [trial_eq36]
  decide +kernel
end A154258.SegmentedPrimeCover.B21404001
