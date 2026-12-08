module

public import Segment6704001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B6704001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check20 : (divisorPage 20).all (testPrime flags 6696024 107976) = true := by
  rw [trial_eq20]
  decide +kernel
end A154258.SegmentedPrimeCover.B6704001
