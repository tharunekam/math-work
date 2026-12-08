module

public import Segment27004001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B27004001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check10 : (divisorPage 10).all (testPrime flags 26859288 244712) = true := by
  rw [trial_eq10]
  decide +kernel
theorem check11 : (divisorPage 11).all (testPrime flags 26859288 244712) = true := by
  rw [trial_eq11]
  decide +kernel
end A154258.SegmentedPrimeCover.B27004001
