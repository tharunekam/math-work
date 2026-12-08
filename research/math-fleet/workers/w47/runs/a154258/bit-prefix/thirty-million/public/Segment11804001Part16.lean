module

public import Segment11804001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B11804001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check16 : (divisorPage 16).all (testPrime flags 11785128 118872) = true := by
  rw [trial_eq16]
  decide +kernel
theorem check17 : (divisorPage 17).all (testPrime flags 11785128 118872) = true := by
  rw [trial_eq17]
  decide +kernel
theorem check18 : (divisorPage 18).all (testPrime flags 11785128 118872) = true := by
  rw [trial_eq18]
  decide +kernel
theorem check19 : (divisorPage 19).all (testPrime flags 11785128 118872) = true := by
  rw [trial_eq19]
  decide +kernel
end A154258.SegmentedPrimeCover.B11804001
