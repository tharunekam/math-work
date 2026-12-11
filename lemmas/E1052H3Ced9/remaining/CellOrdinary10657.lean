import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary10657
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[277]? = some 10657 ∧
    ordinaryCells[277]? = some 0x783eb5bbdf7da000ef7d47df5758fbfeea003b68eeb46dd7a03feaed75d75affb51f576d7d76beaed01daebff57fdff6f57fdff5d75daef51dbdbad6f6f7aeef77bdf568fdab6d768df6dad7d5f6d35 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 10657 0x783eb5bbdf7da000ef7d47df5758fbfeea003b68eeb46dd7a03feaed75d75affb51f576d7d76beaed01daebff57fdff6f57fdff5d75daef51dbdbad6f6f7aeef77bdf568fdab6d768df6dad7d5f6d35 = true := by decide +kernel

theorem closed : (searchMode 10657 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary10657
