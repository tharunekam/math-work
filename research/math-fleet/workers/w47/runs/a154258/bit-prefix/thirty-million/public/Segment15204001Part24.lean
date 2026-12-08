module

public import Segment15204001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B15204001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check24 : (divisorPage 24).all (testPrime flags 15176496 127504) = true := by
  rw [trial_eq24]
  decide +kernel
theorem check25 : (divisorPage 25).all (testPrime flags 15176496 127504) = true := by
  rw [trial_eq25]
  decide +kernel
theorem check26 : (divisorPage 26).all (testPrime flags 15176496 127504) = true := by
  rw [trial_eq26]
  decide +kernel
theorem check27 : (divisorPage 27).all (testPrime flags 15176496 127504) = true := by
  rw [trial_eq27]
  decide +kernel
end A154258.SegmentedPrimeCover.B15204001
