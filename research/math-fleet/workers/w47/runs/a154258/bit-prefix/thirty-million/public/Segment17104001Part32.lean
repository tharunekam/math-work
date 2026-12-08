module

public import Segment17104001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B17104001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check32 : (divisorPage 32).all (testPrime flags 17075328 128672) = true := by
  rw [trial_eq32]
  decide +kernel
end A154258.SegmentedPrimeCover.B17104001
