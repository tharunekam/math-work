import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary7069
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[146]? = some 7069 ∧
    ordinaryCells[146]? = some 0x1dae0e83efabbdf56df76bfed5b6ededa3ada37dfeffaeeaeedf77b7aeef77bdf568ed7db6b5b29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 7069 0x1dae0e83efabbdf56df76bfed5b6ededa3ada37dfeffaeeaeedf77b7aeef77bdf568ed7db6b5b29 = true := by decide +kernel

theorem closed : (searchMode 7069 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary7069
