module

public import Segment12504001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B12504001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check0 : (divisorPage 0).all (testPrime flags 12350920 253080) = true := by
  rw [trial_eq0]
  decide +kernel
theorem check1 : (divisorPage 1).all (testPrime flags 12350920 253080) = true := by
  rw [trial_eq1]
  decide +kernel
end A154258.SegmentedPrimeCover.B12504001
