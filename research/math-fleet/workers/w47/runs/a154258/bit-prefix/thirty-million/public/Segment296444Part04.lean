module

public import Segment296444Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B296444
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check4 : (divisorPage 4).all (testPrime flags 289608 106835) = true := by
  rw [trial_eq4]
  decide +kernel
end A154258.SegmentedPrimeCover.B296444
