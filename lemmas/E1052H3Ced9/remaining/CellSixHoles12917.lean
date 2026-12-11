import PureNumericDefault

namespace E1052H3Ced9.Remaining.SixHoles12917
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : sixHoleRows[37]? = some 12917 ∧
    sixHolesCells[37]? = some 0xf007df5068dd1b5de803b46fab56b76edd7dded7db5b1eadefaead83d6dd5ff6adb768ebad1b7b7bd777bef7d5a37db6b5b37 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .sixHoles 12917 0xf007df5068dd1b5de803b46fab56b76edd7dded7db5b1eadefaead83d6dd5ff6adb768ebad1b7b7bd777bef7d5a37db6b5b37 = true := by decide +kernel

theorem closed : (searchMode 12917 53 .sixHoles).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.SixHoles12917
