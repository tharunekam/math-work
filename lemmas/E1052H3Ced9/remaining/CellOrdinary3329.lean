import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary3329
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[22]? = some 3329 ∧
    ordinaryCells[22]? = some 0x3c00077dd07efebfaebeafb5afa83bd7d5f57eb5f5ebeb7b1faeadbdeadd1ff57df5a000ebb5d763aedda036eef7bfeffbfedff7d5d75f51d1beaeedf77aeef77bdf568ed7db6b5b2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 3329 0x3c00077dd07efebfaebeafb5afa83bd7d5f57eb5f5ebeb7b1faeadbdeadd1ff57df5a000ebb5d763aedda036eef7bfeffbfedff7d5d75f51d1beaeedf77aeef77bdf568ed7db6b5b2f = true := by decide +kernel

theorem closed : (searchMode 3329 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary3329
