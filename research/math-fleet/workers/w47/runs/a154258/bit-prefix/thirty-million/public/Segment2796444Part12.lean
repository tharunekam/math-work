module

public import Segment2796444Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B2796444
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check12 : (divisorPage 12).all (testPrime flags 2788464 107979) = true := by
  rw [trial_eq12]
  decide +kernel
end A154258.SegmentedPrimeCover.B2796444
