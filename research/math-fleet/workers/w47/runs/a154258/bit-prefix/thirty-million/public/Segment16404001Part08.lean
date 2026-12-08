module

public import Segment16404001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B16404001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check8 : (divisorPage 8).all (testPrime flags 16381664 122336) = true := by
  rw [trial_eq8]
  decide +kernel
theorem check9 : (divisorPage 9).all (testPrime flags 16381664 122336) = true := by
  rw [trial_eq9]
  decide +kernel
end A154258.SegmentedPrimeCover.B16404001
