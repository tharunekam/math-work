module

public import Segment18604001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B18604001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check10 : (divisorPage 10).all (testPrime flags 18461848 242152) = true := by
  rw [trial_eq10]
  decide +kernel
theorem check11 : (divisorPage 11).all (testPrime flags 18461848 242152) = true := by
  rw [trial_eq11]
  decide +kernel
end A154258.SegmentedPrimeCover.B18604001
