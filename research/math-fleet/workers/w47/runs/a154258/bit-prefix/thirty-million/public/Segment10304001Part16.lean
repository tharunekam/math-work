module

public import Segment10304001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B10304001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check16 : (divisorPage 16).all (testPrime flags 10115504 288496) = true := by
  rw [trial_eq16]
  decide +kernel
theorem check17 : (divisorPage 17).all (testPrime flags 10115504 288496) = true := by
  rw [trial_eq17]
  decide +kernel
end A154258.SegmentedPrimeCover.B10304001
