module

public import Segment16404001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B16404001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check20 : (divisorPage 20).all (testPrime flags 16381664 122336) = true := by
  rw [trial_eq20]
  decide +kernel
theorem check21 : (divisorPage 21).all (testPrime flags 16381664 122336) = true := by
  rw [trial_eq21]
  decide +kernel
end A154258.SegmentedPrimeCover.B16404001
