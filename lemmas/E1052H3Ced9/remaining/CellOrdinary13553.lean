import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary13553
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[395]? = some 13553 ∧
    ordinaryCells[395]? = some 0x3b5c1da03df7da375d775f560fd7fdff756dbeda3ed6d1bfebd5ddbefb7aeef77bdf568ed7db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 13553 0x3b5c1da03df7da375d775f560fd7fdff756dbeda3ed6d1bfebd5ddbefb7aeef77bdf568ed7db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 13553 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary13553
