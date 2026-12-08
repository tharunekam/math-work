module

public import Segment21504001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B21504001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check36 : (divisorPage 36).all (testPrime flags 21481664 122336) = true := by
  rw [trial_eq36]
  decide +kernel
end A154258.SegmentedPrimeCover.B21504001
