module

public import Segment15004001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B15004001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check28 : (divisorPage 28).all (testPrime flags 14995464 108536) = true := by
  rw [trial_eq28]
  decide +kernel
theorem check29 : (divisorPage 29).all (testPrime flags 14995464 108536) = true := by
  rw [trial_eq29]
  decide +kernel
theorem check30 : (divisorPage 30).all (testPrime flags 14995464 108536) = true := by
  rw [trial_eq30]
  decide +kernel
end A154258.SegmentedPrimeCover.B15004001
