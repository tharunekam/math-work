module

public import Segment3496444Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B3496444
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check14 : (divisorPage 14).all (testPrime flags 3375040 221403) = true := by
  rw [trial_eq14]
  decide +kernel
end A154258.SegmentedPrimeCover.B3496444
