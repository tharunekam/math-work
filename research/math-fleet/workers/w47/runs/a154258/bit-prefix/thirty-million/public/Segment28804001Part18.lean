module

public import Segment28804001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B28804001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check18 : (divisorPage 18).all (testPrime flags 28682600 221400) = true := by
  rw [trial_eq18]
  decide +kernel
theorem check19 : (divisorPage 19).all (testPrime flags 28682600 221400) = true := by
  rw [trial_eq19]
  decide +kernel
end A154258.SegmentedPrimeCover.B28804001
