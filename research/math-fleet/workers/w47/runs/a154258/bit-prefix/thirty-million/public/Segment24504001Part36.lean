module

public import Segment24504001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B24504001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check36 : (divisorPage 36).all (testPrime flags 24457624 146376) = true := by
  rw [trial_eq36]
  decide +kernel
theorem check37 : (divisorPage 37).all (testPrime flags 24457624 146376) = true := by
  rw [trial_eq37]
  decide +kernel
theorem check38 : (divisorPage 38).all (testPrime flags 24457624 146376) = true := by
  rw [trial_eq38]
  decide +kernel
end A154258.SegmentedPrimeCover.B24504001
