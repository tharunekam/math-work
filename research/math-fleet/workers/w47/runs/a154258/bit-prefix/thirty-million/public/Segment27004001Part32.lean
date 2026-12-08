module

public import Segment27004001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B27004001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check32 : (divisorPage 32).all (testPrime flags 26859288 244712) = true := by
  rw [trial_eq32]
  decide +kernel
theorem check33 : (divisorPage 33).all (testPrime flags 26859288 244712) = true := by
  rw [trial_eq33]
  decide +kernel
end A154258.SegmentedPrimeCover.B27004001
