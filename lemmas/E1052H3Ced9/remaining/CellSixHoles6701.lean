import PureNumericDefault

namespace E1052H3Ced9.Remaining.SixHoles6701
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : sixHoleRows[21]? = some 6701 ∧
    sixHolesCells[21]? = some 0xf7af5deb007df576b63bd6eb6ddda0ea3ad6d7affb56df68eda0d3ba7bf6fbfd7fda8fada376ae3dfb7d757bef475addd76fb6dd7af7aef5efbdff63bbf7dff6ffbd5a0eb18ded7a3f6b7ddbab5b38 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .sixHoles 6701 0xf7af5deb007df576b63bd6eb6ddda0ea3ad6d7affb56df68eda0d3ba7bf6fbfd7fda8fada376ae3dfb7d757bef475addd76fb6dd7af7aef5efbdff63bbf7dff6ffbd5a0eb18ded7a3f6b7ddbab5b38 = true := by decide +kernel

theorem closed : (searchMode 6701 53 .sixHoles).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.SixHoles6701
