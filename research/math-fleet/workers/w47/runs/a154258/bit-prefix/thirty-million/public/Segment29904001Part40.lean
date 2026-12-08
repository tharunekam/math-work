module

public import Segment29904001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B29904001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check40 : (divisorPage 40).all (testPrime flags 29893024 106976) = true := by
  rw [trial_eq40]
  decide +kernel
theorem check41 : (divisorPage 41).all (testPrime flags 29893024 106976) = true := by
  rw [trial_eq41]
  decide +kernel
theorem check42 : (divisorPage 42).all (testPrime flags 29893024 106976) = true := by
  rw [trial_eq42]
  decide +kernel
end A154258.SegmentedPrimeCover.B29904001
