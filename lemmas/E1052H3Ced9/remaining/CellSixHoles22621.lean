import PureNumericDefault

namespace E1052H3Ced9.Remaining.SixHoles22621
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : sixHoleRows[66]? = some 22621 ∧
    sixHolesCells[66]? = some 0xf01836db7bd1f5d6edef5d6f7df6ebbc7bebef7defa831f57b5f57bdda31d78dddaeff7fd01f56f763777ebfeffaffbfebabefbfab0006f5dac3760ddbbd5ef7df7df7dbeff7dfeffbfeffbfeffaadd6ed1ff7fbfeaead1b7b7bd777bef7d5a37db6b5b37 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .sixHoles 22621 0xf01836db7bd1f5d6edef5d6f7df6ebbc7bebef7defa831f57b5f57bdda31d78dddaeff7fd01f56f763777ebfeffaffbfebabefbfab0006f5dac3760ddbbd5ef7df7df7dbeff7dfeffbfeffbfeffaadd6ed1ff7fbfeaead1b7b7bd777bef7d5a37db6b5b37 = true := by decide +kernel

theorem closed : (searchMode 22621 53 .sixHoles).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.SixHoles22621
