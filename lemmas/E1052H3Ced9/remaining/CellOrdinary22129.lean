import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary22129
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[740]? = some 22129 ∧
    ordinaryCells[740]? = some 0x37001360368003b6b63ba03f56fd76b1bf7eff577fabe800eb7a0fb5d6ddebab6ffabb6800ddfabd475b46eaeedef5ddeef7beaffb501d7db6bef56ed2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 22129 0x37001360368003b6b63ba03f56fd76b1bf7eff577fabe800eb7a0fb5d6ddebab6ffabb6800ddfabd475b46eaeedef5ddeef7beaffb501d7db6bef56ed2c = true := by decide +kernel

theorem closed : (searchMode 22129 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary22129
