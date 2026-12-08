module

public import Segment10304001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B10304001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check12 : (divisorPage 12).all (testPrime flags 10115504 288496) = true := by
  rw [trial_eq12]
  decide +kernel
theorem check13 : (divisorPage 13).all (testPrime flags 10115504 288496) = true := by
  rw [trial_eq13]
  decide +kernel
end A154258.SegmentedPrimeCover.B10304001
