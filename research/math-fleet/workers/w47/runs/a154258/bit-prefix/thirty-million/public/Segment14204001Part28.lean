module

public import Segment14204001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B14204001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check28 : (divisorPage 28).all (testPrime flags 14157632 146368) = true := by
  rw [trial_eq28]
  decide +kernel
end A154258.SegmentedPrimeCover.B14204001
