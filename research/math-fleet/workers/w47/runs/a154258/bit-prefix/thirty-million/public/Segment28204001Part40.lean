module

public import Segment28204001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B28204001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check40 : (divisorPage 40).all (testPrime flags 28149656 154344) = true := by
  rw [trial_eq40]
  decide +kernel
theorem check41 : (divisorPage 41).all (testPrime flags 28149656 154344) = true := by
  rw [trial_eq41]
  decide +kernel
end A154258.SegmentedPrimeCover.B28204001
