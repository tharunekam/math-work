import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary21157
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[695]? = some 21157 ∧
    ordinaryCells[695]? = some 0xf001f5d6fbefaa7bea375d775f5603f5ff7fdff6adb768fb5f7ddad1b7b7bd777bef7d5a37db6b5b2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 21157 0xf001f5d6fbefaa7bea375d775f5603f5ff7fdff6adb768fb5f7ddad1b7b7bd777bef7d5a37db6b5b2a = true := by decide +kernel

theorem closed : (searchMode 21157 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary21157
