module

public import Segment2196444Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B2196444
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check0 : (divisorPage 0).all (testPrime flags 2167344 129099) = true := by
  rw [trial_eq0]
  decide +kernel
theorem check1 : (divisorPage 1).all (testPrime flags 2167344 129099) = true := by
  rw [trial_eq1]
  decide +kernel
theorem check2 : (divisorPage 2).all (testPrime flags 2167344 129099) = true := by
  rw [trial_eq2]
  decide +kernel
theorem check3 : (divisorPage 3).all (testPrime flags 2167344 129099) = true := by
  rw [trial_eq3]
  decide +kernel
end A154258.SegmentedPrimeCover.B2196444
