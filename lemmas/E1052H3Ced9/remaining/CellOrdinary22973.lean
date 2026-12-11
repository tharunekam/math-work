import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary22973
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[769]? = some 22973 ∧
    ordinaryCells[769]? = some 0x6e03bdf7df576debeac75baf5ff7fdd5b75ed76d1f6b68ddabbb7b7aeef77bdf568ed7db6b5b32 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 22973 0x6e03bdf7df576debeac75baf5ff7fdd5b75ed76d1f6b68ddabbb7b7aeef77bdf568ed7db6b5b32 = true := by decide +kernel

theorem closed : (searchMode 22973 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary22973
