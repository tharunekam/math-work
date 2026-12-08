module

public import Segment26404001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B26404001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check40 : (divisorPage 40).all (testPrime flags 26342944 161056) = true := by
  rw [trial_eq40]
  decide +kernel
end A154258.SegmentedPrimeCover.B26404001
