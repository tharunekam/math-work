module

public import Segment26504001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B26504001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check40 : (divisorPage 40).all (testPrime flags 26486288 117712) = true := by
  rw [trial_eq40]
  decide +kernel
end A154258.SegmentedPrimeCover.B26504001
