module

public import Segment1096444Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B1096444
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check8 : (divisorPage 8).all (testPrime flags 1081752 114691) = true := by
  rw [trial_eq8]
  decide +kernel
end A154258.SegmentedPrimeCover.B1096444
