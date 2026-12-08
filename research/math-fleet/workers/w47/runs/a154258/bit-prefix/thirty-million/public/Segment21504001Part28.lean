module

public import Segment21504001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B21504001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check28 : (divisorPage 28).all (testPrime flags 21481664 122336) = true := by
  rw [trial_eq28]
  decide +kernel
theorem check29 : (divisorPage 29).all (testPrime flags 21481664 122336) = true := by
  rw [trial_eq29]
  decide +kernel
theorem check30 : (divisorPage 30).all (testPrime flags 21481664 122336) = true := by
  rw [trial_eq30]
  decide +kernel
theorem check31 : (divisorPage 31).all (testPrime flags 21481664 122336) = true := by
  rw [trial_eq31]
  decide +kernel
end A154258.SegmentedPrimeCover.B21504001
