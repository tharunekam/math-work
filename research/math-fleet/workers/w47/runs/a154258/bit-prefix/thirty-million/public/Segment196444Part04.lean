module

public import Segment196444Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B196444
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check4 : (divisorPage 4).all (testPrime flags 193400 103043) = true := by
  rw [trial_eq4]
  decide +kernel
end A154258.SegmentedPrimeCover.B196444
