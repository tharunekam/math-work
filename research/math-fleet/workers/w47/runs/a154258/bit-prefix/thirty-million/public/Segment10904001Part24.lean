module

public import Segment10904001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B10904001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check24 : (divisorPage 24).all (testPrime flags 10828944 175056) = true := by
  rw [trial_eq24]
  decide +kernel
theorem check25 : (divisorPage 25).all (testPrime flags 10828944 175056) = true := by
  rw [trial_eq25]
  decide +kernel
end A154258.SegmentedPrimeCover.B10904001
