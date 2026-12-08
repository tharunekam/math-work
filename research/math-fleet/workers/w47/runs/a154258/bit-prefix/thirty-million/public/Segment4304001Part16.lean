module

public import Segment4304001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B4304001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check16 : (divisorPage 16).all (testPrime flags 4275336 128664) = true := by
  rw [trial_eq16]
  decide +kernel
end A154258.SegmentedPrimeCover.B4304001
