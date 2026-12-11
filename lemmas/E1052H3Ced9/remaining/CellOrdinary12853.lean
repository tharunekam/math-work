import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary12853
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[368]? = some 12853 ∧
    ordinaryCells[368]? = some 0x1dae00fd76eafed1d7f6d6faeb401ddbefa83d1f41e8fa03badbebad80df5d6f6fb7ebab75d7b5f6b6eddb47fdbbafab469de7b5f7fd5d5dbb7ae8f6b7dfd7f6ef76f7bead1db5dedbab5b30 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 12853 0x1dae00fd76eafed1d7f6d6faeb401ddbefa83d1f41e8fa03badbebad80df5d6f6fb7ebab75d7b5f6b6eddb47fdbbafab469de7b5f7fd5d5dbb7ae8f6b7dfd7f6ef76f7bead1db5dedbab5b30 = true := by decide +kernel

theorem closed : (searchMode 12853 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary12853
