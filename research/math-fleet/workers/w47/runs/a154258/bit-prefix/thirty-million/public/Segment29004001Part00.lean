module

public import Segment29004001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B29004001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check0 : (divisorPage 0).all (testPrime flags 28882600 221400) = true := by
  rw [trial_eq0]
  decide +kernel
theorem check1 : (divisorPage 1).all (testPrime flags 28882600 221400) = true := by
  rw [trial_eq1]
  decide +kernel
end A154258.SegmentedPrimeCover.B29004001
