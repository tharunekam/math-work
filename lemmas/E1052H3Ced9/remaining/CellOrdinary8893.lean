import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary8893
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[214]? = some 8893 ∧
    ordinaryCells[214]? = some 0x875d68075e8f75ebab8000eddd5dd01f5774746eed1beadf6ffdffdaeaffdffdadff6b7dea0003ed76b7407ebaba03ab75f5dd7fd5db401dac01d47df56d77fd5deb7475a0dd7d83bb5f576b6faebeded5dbb5d5ddbdebbbd3dfdfdfdabb41f56b077d5ff57deadebfb5ededdef7d5a31f6c7dad756ed31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 8893 0x875d68075e8f75ebab8000eddd5dd01f5774746eed1beadf6ffdffdaeaffdffdadff6b7dea0003ed76b7407ebaba03ab75f5dd7fd5db401dac01d47df56d77fd5deb7475a0dd7d83bb5f576b6faebeded5dbb5d5ddbdebbbd3dfdfdfdabb41f56b077d5ff57deadebfb5ededdef7d5a31f6c7dad756ed31 = true := by decide +kernel

theorem closed : (searchMode 8893 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary8893
