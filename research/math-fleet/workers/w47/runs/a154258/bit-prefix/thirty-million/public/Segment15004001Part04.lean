module

public import Segment15004001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B15004001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check4 : (divisorPage 4).all (testPrime flags 14995464 108536) = true := by
  rw [trial_eq4]
  decide +kernel
theorem check5 : (divisorPage 5).all (testPrime flags 14995464 108536) = true := by
  rw [trial_eq5]
  decide +kernel
theorem check6 : (divisorPage 6).all (testPrime flags 14995464 108536) = true := by
  rw [trial_eq6]
  decide +kernel
theorem check7 : (divisorPage 7).all (testPrime flags 14995464 108536) = true := by
  rw [trial_eq7]
  decide +kernel
end A154258.SegmentedPrimeCover.B15004001
