module

public import Segment14304001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B14304001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check6 : (divisorPage 6).all (testPrime flags 14283248 120752) = true := by
  rw [trial_eq6]
  decide +kernel
theorem check7 : (divisorPage 7).all (testPrime flags 14283248 120752) = true := by
  rw [trial_eq7]
  decide +kernel
end A154258.SegmentedPrimeCover.B14304001
