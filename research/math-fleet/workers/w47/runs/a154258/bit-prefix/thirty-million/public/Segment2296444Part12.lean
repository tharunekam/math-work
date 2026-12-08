module

public import Segment2296444Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B2296444
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check12 : (divisorPage 12).all (testPrime flags 2267776 128667) = true := by
  rw [trial_eq12]
  decide +kernel
end A154258.SegmentedPrimeCover.B2296444
