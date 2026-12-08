module

public import Segment396444Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B396444
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check4 : (divisorPage 4).all (testPrime flags 390832 105611) = true := by
  rw [trial_eq4]
  decide +kernel
theorem check5 : (divisorPage 5).all (testPrime flags 390832 105611) = true := by
  rw [trial_eq5]
  decide +kernel
end A154258.SegmentedPrimeCover.B396444
