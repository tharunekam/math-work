import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary10333
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[264]? = some 10333 ∧
    ordinaryCells[264]? = some 0xf001f6f7d5ff7fddb5b07a80ea0db5be80ffbfead1eb7d7fdabfed5bbeaf475bbafabb6d07fdbd6d1db5dabbb777aeef77bdf568ed7db6b5b2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 10333 0xf001f6f7d5ff7fddb5b07a80ea0db5be80ffbfead1eb7d7fdabfed5bbeaf475bbafabb6d07fdbd6d1db5dabbb777aeef77bdf568ed7db6b5b2e = true := by decide +kernel

theorem closed : (searchMode 10333 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary10333
