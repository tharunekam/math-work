module

public import Segment25004001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B25004001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check36 : (divisorPage 36).all (testPrime flags 24957192 146808) = true := by
  rw [trial_eq36]
  decide +kernel
theorem check37 : (divisorPage 37).all (testPrime flags 24957192 146808) = true := by
  rw [trial_eq37]
  decide +kernel
theorem check38 : (divisorPage 38).all (testPrime flags 24957192 146808) = true := by
  rw [trial_eq38]
  decide +kernel
theorem check39 : (divisorPage 39).all (testPrime flags 24957192 146808) = true := by
  rw [trial_eq39]
  decide +kernel
end A154258.SegmentedPrimeCover.B25004001
