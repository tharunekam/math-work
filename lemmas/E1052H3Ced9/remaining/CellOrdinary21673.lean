import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary21673
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[719]? = some 21673 ∧
    ordinaryCells[719]? = some 0x76b800fb5d6eb5ebd7575d6baf7d683adead1f57fd7abbb7df7d7aeef77bdf568ed7db6b5b2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 21673 0x76b800fb5d6eb5ebd7575d6baf7d683adead1f57fd7abbb7df7d7aeef77bdf568ed7db6b5b2c = true := by decide +kernel

theorem closed : (searchMode 21673 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary21673
