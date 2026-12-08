module

public import Segment28804001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B28804001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check38 : (divisorPage 38).all (testPrime flags 28682600 221400) = true := by
  rw [trial_eq38]
  decide +kernel
theorem check39 : (divisorPage 39).all (testPrime flags 28682600 221400) = true := by
  rw [trial_eq39]
  decide +kernel
end A154258.SegmentedPrimeCover.B28804001
