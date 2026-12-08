module

public import Segment29004001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B29004001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check2 : (divisorPage 2).all (testPrime flags 28882600 221400) = true := by
  rw [trial_eq2]
  decide +kernel
theorem check3 : (divisorPage 3).all (testPrime flags 28882600 221400) = true := by
  rw [trial_eq3]
  decide +kernel
end A154258.SegmentedPrimeCover.B29004001
