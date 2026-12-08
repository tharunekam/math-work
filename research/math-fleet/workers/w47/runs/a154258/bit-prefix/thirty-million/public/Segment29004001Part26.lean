module

public import Segment29004001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B29004001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check26 : (divisorPage 26).all (testPrime flags 28882600 221400) = true := by
  rw [trial_eq26]
  decide +kernel
theorem check27 : (divisorPage 27).all (testPrime flags 28882600 221400) = true := by
  rw [trial_eq27]
  decide +kernel
end A154258.SegmentedPrimeCover.B29004001
