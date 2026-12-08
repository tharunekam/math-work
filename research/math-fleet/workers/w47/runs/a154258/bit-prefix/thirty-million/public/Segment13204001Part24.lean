module

public import Segment13204001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B13204001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check24 : (divisorPage 24).all (testPrime flags 13183248 120752) = true := by
  rw [trial_eq24]
  decide +kernel
end A154258.SegmentedPrimeCover.B13204001
