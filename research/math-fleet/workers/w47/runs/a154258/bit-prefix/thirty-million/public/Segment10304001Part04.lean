module

public import Segment10304001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B10304001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check4 : (divisorPage 4).all (testPrime flags 10115504 288496) = true := by
  rw [trial_eq4]
  decide +kernel
theorem check5 : (divisorPage 5).all (testPrime flags 10115504 288496) = true := by
  rw [trial_eq5]
  decide +kernel
end A154258.SegmentedPrimeCover.B10304001
