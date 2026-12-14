import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary4217
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[47]? = some 4217 ∧
    ordinaryCells[47]? = some 0x318ebf7ffff57f5ffd57d6fadaf41d7d7fd58df7efdff56f5800003aeddf51d5de377f57beafb5f57406375d6bfeffbfed5d1da3a036ddd6b7df7dafd5775f51da000ff5d6e80375e8ddfdff5d5db76bab8f7fdeb6f7a0faf5bbb406dbf5f6aed7bd776836df6aed7aefeff6f7fd8f7efbfedff7ab41ebad7ddbebab5b2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 4217 0x318ebf7ffff57f5ffd57d6fadaf41d7d7fd58df7efdff56f5800003aeddf51d5de377f57beafb5f57406375d6bfeffbfed5d1da3a036ddd6b7df7dafd5775f51da000ff5d6e80375e8ddfdff5d5db76bab8f7fdeb6f7a0faf5bbb406dbf5f6aed7bd776836df6aed7aefeff6f7fd8f7efbfedff7ab41ebad7ddbebab5b2e = true := by decide +kernel

theorem closed : (searchMode 4217 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary4217
