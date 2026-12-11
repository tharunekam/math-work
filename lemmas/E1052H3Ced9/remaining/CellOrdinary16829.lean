import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary16829
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[520]? = some 16829 ∧
    ordinaryCells[520]? = some 0x78003ed75d6c18debf5d58f46dbfeaed075d6bb58dbdbdebbbddef7d5a37db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 16829 0x78003ed75d6c18debf5d58f46dbfeaed075d6bb58dbdbdebbbddef7d5a37db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 16829 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary16829
