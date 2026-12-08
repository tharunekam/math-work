module

public import Segment28204001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B28204001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check8 : (divisorPage 8).all (testPrime flags 28149656 154344) = true := by
  rw [trial_eq8]
  decide +kernel
theorem check9 : (divisorPage 9).all (testPrime flags 28149656 154344) = true := by
  rw [trial_eq9]
  decide +kernel
theorem check10 : (divisorPage 10).all (testPrime flags 28149656 154344) = true := by
  rw [trial_eq10]
  decide +kernel
theorem check11 : (divisorPage 11).all (testPrime flags 28149656 154344) = true := by
  rw [trial_eq11]
  decide +kernel
end A154258.SegmentedPrimeCover.B28204001
