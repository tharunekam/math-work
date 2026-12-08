module

public import Segment10904001Data
public import TrialDivisors
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B10904001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem check0 : (divisorPage 0).all (testPrime flags 10828944 175056) = true := by
  rw [trial_eq0]
  decide +kernel
theorem check1 : (divisorPage 1).all (testPrime flags 10828944 175056) = true := by
  rw [trial_eq1]
  decide +kernel
theorem check2 : (divisorPage 2).all (testPrime flags 10828944 175056) = true := by
  rw [trial_eq2]
  decide +kernel
theorem check3 : (divisorPage 3).all (testPrime flags 10828944 175056) = true := by
  rw [trial_eq3]
  decide +kernel
end A154258.SegmentedPrimeCover.B10904001
