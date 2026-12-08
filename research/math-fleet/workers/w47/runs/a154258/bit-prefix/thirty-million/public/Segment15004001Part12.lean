module

public import Segment15004001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B15004001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check12 : (divisorPage 12).all (testPrime flags 14995464 108536) = true := by
  rw [trial_eq12]
  decide +kernel
theorem check13 : (divisorPage 13).all (testPrime flags 14995464 108536) = true := by
  rw [trial_eq13]
  decide +kernel
theorem check14 : (divisorPage 14).all (testPrime flags 14995464 108536) = true := by
  rw [trial_eq14]
  decide +kernel
theorem check15 : (divisorPage 15).all (testPrime flags 14995464 108536) = true := by
  rw [trial_eq15]
  decide +kernel
end A154258.SegmentedPrimeCover.B15004001
