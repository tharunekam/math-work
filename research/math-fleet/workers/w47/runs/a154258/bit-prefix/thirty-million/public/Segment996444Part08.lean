module

public import Segment996444Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B996444
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check8 : (divisorPage 8).all (testPrime flags 982472 113971) = true := by
  rw [trial_eq8]
  decide +kernel
end A154258.SegmentedPrimeCover.B996444
