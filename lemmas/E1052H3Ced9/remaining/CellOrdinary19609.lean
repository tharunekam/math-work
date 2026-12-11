import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary19609
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[632]? = some 19609 ∧
    ordinaryCells[632]? = some 0xf0007df576b63ebad7fdab1bfeaeda0eb6836f6f7aeef77bdf57501bedb5f56ed28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 19609 0xf0007df576b63ebad7fdab1bfeaeda0eb6836f6f7aeef77bdf57501bedb5f56ed28 = true := by decide +kernel

theorem closed : (searchMode 19609 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary19609
