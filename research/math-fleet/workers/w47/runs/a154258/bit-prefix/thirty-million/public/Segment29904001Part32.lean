module

public import Segment29904001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B29904001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check32 : (divisorPage 32).all (testPrime flags 29893024 106976) = true := by
  rw [trial_eq32]
  decide +kernel
theorem check33 : (divisorPage 33).all (testPrime flags 29893024 106976) = true := by
  rw [trial_eq33]
  decide +kernel
theorem check34 : (divisorPage 34).all (testPrime flags 29893024 106976) = true := by
  rw [trial_eq34]
  decide +kernel
theorem check35 : (divisorPage 35).all (testPrime flags 29893024 106976) = true := by
  rw [trial_eq35]
  decide +kernel
end A154258.SegmentedPrimeCover.B29904001
