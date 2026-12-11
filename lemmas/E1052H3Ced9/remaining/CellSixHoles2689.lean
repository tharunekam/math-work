import PureNumericDefault

namespace E1052H3Ced9.Remaining.SixHoles2689
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : sixHoleRows[0]? = some 2689 ∧
    sixHolesCells[0]? = some 0xf00000068000026d5fff56c7831bf1fff6d07adadbfd5f7d5daed60f68eb5d75a3dbb7effaaebadf5ff6add7afabb406f5d6fa8fb6babdbdebbbddef7d5a37db6b5b37 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .sixHoles 2689 0xf00000068000026d5fff56c7831bf1fff6d07adadbfd5f7d5daed60f68eb5d75a3dbb7effaaebadf5ff6add7afabb406f5d6fa8fb6babdbdebbbddef7d5a37db6b5b37 = true := by decide +kernel

theorem closed : (searchMode 2689 53 .sixHoles).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.SixHoles2689
