module

public import Segment14104001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B14104001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check28 : (divisorPage 28).all (testPrime flags 14086280 117720) = true := by
  rw [trial_eq28]
  decide +kernel
theorem check29 : (divisorPage 29).all (testPrime flags 14086280 117720) = true := by
  rw [trial_eq29]
  decide +kernel
end A154258.SegmentedPrimeCover.B14104001
