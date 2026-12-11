import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary16417
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[505]? = some 16417 ∧
    ordinaryCells[505]? = some 0x37000076b5d7df575d6eb5fdb5adb5f6eadbfeaeda003ada375776f7aeef77bdf57501d7db6beaeaed32 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 16417 0x37000076b5d7df575d6eb5fdb5adb5f6eadbfeaeda003ada375776f7aeef77bdf57501d7db6beaeaed32 = true := by decide +kernel

theorem closed : (searchMode 16417 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary16417
