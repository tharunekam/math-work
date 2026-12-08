module

public import Segment28704001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B28704001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check40 : (divisorPage 40).all (testPrime flags 28683248 120752) = true := by
  rw [trial_eq40]
  decide +kernel
theorem check41 : (divisorPage 41).all (testPrime flags 28683248 120752) = true := by
  rw [trial_eq41]
  decide +kernel
end A154258.SegmentedPrimeCover.B28704001
