module

public import Segment2796444Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B2796444
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check10 : (divisorPage 10).all (testPrime flags 2788464 107979) = true := by
  rw [trial_eq10]
  decide +kernel
end A154258.SegmentedPrimeCover.B2796444
