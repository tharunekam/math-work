import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary11701
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[316]? = some 11701 ∧
    ordinaryCells[316]? = some 0x18ebadeb5c001275a09d6bd5dfbdfdb407dabfdff5775efabab433abaffffbfffeab6ebdaeda3b5b46ed5ddbdbd77783f68faf5eb7f7b7dbbdefab476bed6fb638f5b6db5d5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 11701 0x18ebadeb5c001275a09d6bd5dfbdfdb407dabfdff5775efabab433abaffffbfffeab6ebdaeda3b5b46ed5ddbdbd77783f68faf5eb7f7b7dbbdefab476bed6fb638f5b6db5d5b28 = true := by decide +kernel

theorem closed : (searchMode 11701 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary11701
