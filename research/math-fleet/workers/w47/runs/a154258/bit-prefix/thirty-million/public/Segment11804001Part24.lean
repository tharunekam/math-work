module

public import Segment11804001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B11804001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check24 : (divisorPage 24).all (testPrime flags 11785128 118872) = true := by
  rw [trial_eq24]
  decide +kernel
theorem check25 : (divisorPage 25).all (testPrime flags 11785128 118872) = true := by
  rw [trial_eq25]
  decide +kernel
theorem check26 : (divisorPage 26).all (testPrime flags 11785128 118872) = true := by
  rw [trial_eq26]
  decide +kernel
end A154258.SegmentedPrimeCover.B11804001
