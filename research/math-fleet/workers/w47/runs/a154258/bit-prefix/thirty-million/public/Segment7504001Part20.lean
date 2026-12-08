module

public import Segment7504001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B7504001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check20 : (divisorPage 20).all (testPrime flags 7457464 146536) = true := by
  rw [trial_eq20]
  decide +kernel
theorem check21 : (divisorPage 21).all (testPrime flags 7457464 146536) = true := by
  rw [trial_eq21]
  decide +kernel
end A154258.SegmentedPrimeCover.B7504001
