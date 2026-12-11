import PureNumericDefault

namespace E1052H3Ced9.Remaining.SixHoles16453
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : sixHoleRows[52]? = some 16453 ∧
    sixHolesCells[52]? = some 0x3c01d5feffabaeafab07fd5a3adb5ffff7fffd501ff5007ab46ebab6ebaeadaef568c60eb7575756b7d7d5da0eb68eb7b7bd777bef7d5a37db6b5b3a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .sixHoles 16453 0x3c01d5feffabaeafab07fd5a3adb5ffff7fffd501ff5007ab46ebab6ebaeadaef568c60eb7575756b7d7d5da0eb68eb7b7bd777bef7d5a37db6b5b3a = true := by decide +kernel

theorem closed : (searchMode 16453 53 .sixHoles).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.SixHoles16453
