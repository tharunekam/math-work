import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary22937
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[767]? = some 22937 ∧
    ordinaryCells[767]? = some 0xdc07df575b7ebfed5b01f5d4fb46ebdd7beafbdf56eadf575f5ae80fab1beadd58db7d47d1f5d7fd5d7b5ed76d1d6d1bfffedabbb7b7aeef77bdf568ed7db6b5b34 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 22937 0xdc07df575b7ebfed5b01f5d4fb46ebdd7beafbdf56eadf575f5ae80fab1beadd58db7d47d1f5d7fd5d7b5ed76d1d6d1bfffedabbb7b7aeef77bdf568ed7db6b5b34 = true := by decide +kernel

theorem closed : (searchMode 22937 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary22937
