module

public import Segment29004001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B29004001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check34 : (divisorPage 34).all (testPrime flags 28882600 221400) = true := by
  rw [trial_eq34]
  decide +kernel
theorem check35 : (divisorPage 35).all (testPrime flags 28882600 221400) = true := by
  rw [trial_eq35]
  decide +kernel
end A154258.SegmentedPrimeCover.B29004001
