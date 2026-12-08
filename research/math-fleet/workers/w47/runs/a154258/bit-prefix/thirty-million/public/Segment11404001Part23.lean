module

public import Segment11404001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B11404001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check23 : (divisorPage 23).all (testPrime flags 11383248 120752) = true := by
  rw [trial_eq23]
  decide +kernel
end A154258.SegmentedPrimeCover.B11404001
