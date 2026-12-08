module

public import Segment10204001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B10204001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check20 : (divisorPage 20).all (testPrime flags 10185128 118872) = true := by
  rw [trial_eq20]
  decide +kernel
theorem check21 : (divisorPage 21).all (testPrime flags 10185128 118872) = true := by
  rw [trial_eq21]
  decide +kernel
theorem check22 : (divisorPage 22).all (testPrime flags 10185128 118872) = true := by
  rw [trial_eq22]
  decide +kernel
theorem check23 : (divisorPage 23).all (testPrime flags 10185128 118872) = true := by
  rw [trial_eq23]
  decide +kernel
end A154258.SegmentedPrimeCover.B10204001
