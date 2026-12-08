module

public import Segment5604001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B5604001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check16 : (divisorPage 16).all (testPrime flags 5595088 108912) = true := by
  rw [trial_eq16]
  decide +kernel
theorem check17 : (divisorPage 17).all (testPrime flags 5595088 108912) = true := by
  rw [trial_eq17]
  decide +kernel
theorem check18 : (divisorPage 18).all (testPrime flags 5595088 108912) = true := by
  rw [trial_eq18]
  decide +kernel
end A154258.SegmentedPrimeCover.B5604001
