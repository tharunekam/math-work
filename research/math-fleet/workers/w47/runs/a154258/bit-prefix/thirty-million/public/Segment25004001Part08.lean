module

public import Segment25004001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B25004001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check8 : (divisorPage 8).all (testPrime flags 24957192 146808) = true := by
  rw [trial_eq8]
  decide +kernel
theorem check9 : (divisorPage 9).all (testPrime flags 24957192 146808) = true := by
  rw [trial_eq9]
  decide +kernel
theorem check10 : (divisorPage 10).all (testPrime flags 24957192 146808) = true := by
  rw [trial_eq10]
  decide +kernel
theorem check11 : (divisorPage 11).all (testPrime flags 24957192 146808) = true := by
  rw [trial_eq11]
  decide +kernel
end A154258.SegmentedPrimeCover.B25004001
