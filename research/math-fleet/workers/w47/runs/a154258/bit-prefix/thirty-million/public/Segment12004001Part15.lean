module

public import Segment12004001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B12004001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check15 : (divisorPage 15).all (testPrime flags 11861488 242512) = true := by
  rw [trial_eq15]
  decide +kernel
end A154258.SegmentedPrimeCover.B12004001
