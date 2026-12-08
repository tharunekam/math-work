module

public import Segment14504001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B14504001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check0 : (divisorPage 0).all (testPrime flags 14475336 128664) = true := by
  rw [trial_eq0]
  decide +kernel
theorem check1 : (divisorPage 1).all (testPrime flags 14475336 128664) = true := by
  rw [trial_eq1]
  decide +kernel
theorem check2 : (divisorPage 2).all (testPrime flags 14475336 128664) = true := by
  rw [trial_eq2]
  decide +kernel
theorem check3 : (divisorPage 3).all (testPrime flags 14475336 128664) = true := by
  rw [trial_eq3]
  decide +kernel
end A154258.SegmentedPrimeCover.B14504001
