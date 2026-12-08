module

public import Segment22004001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B22004001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check28 : (divisorPage 28).all (testPrime flags 21967416 136584) = true := by
  rw [trial_eq28]
  decide +kernel
theorem check29 : (divisorPage 29).all (testPrime flags 21967416 136584) = true := by
  rw [trial_eq29]
  decide +kernel
theorem check30 : (divisorPage 30).all (testPrime flags 21967416 136584) = true := by
  rw [trial_eq30]
  decide +kernel
theorem check31 : (divisorPage 31).all (testPrime flags 21967416 136584) = true := by
  rw [trial_eq31]
  decide +kernel
end A154258.SegmentedPrimeCover.B22004001
