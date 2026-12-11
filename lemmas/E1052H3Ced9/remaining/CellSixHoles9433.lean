import PureNumericDefault

namespace E1052H3Ced9.Remaining.SixHoles9433
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : sixHoleRows[31]? = some 9433 ∧
    sixHolesCells[31]? = some 0x3c07df576b7abebad7fdab5d6ed1f4000701d5b7575f56b75a3aeb776d180e0f76b7d5adb463d76a3fdffff56f51b7b7bd777bef7d5a37db6b5b3b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .sixHoles 9433 0x3c07df576b7abebad7fdab5d6ed1f4000701d5b7575f56b75a3aeb776d180e0f76b7d5adb463d76a3fdffff56f51b7b7bd777bef7d5a37db6b5b3b = true := by decide +kernel

theorem closed : (searchMode 9433 53 .sixHoles).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.SixHoles9433
