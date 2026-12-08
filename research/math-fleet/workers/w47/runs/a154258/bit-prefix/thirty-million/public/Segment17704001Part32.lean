module

public import Segment17704001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B17704001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check32 : (divisorPage 32).all (testPrime flags 17675168 128832) = true := by
  rw [trial_eq32]
  decide +kernel
end A154258.SegmentedPrimeCover.B17704001
