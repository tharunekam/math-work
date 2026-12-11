import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary18353
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[582]? = some 18353 ∧
    ordinaryCells[582]? = some 0x3c07df575bade8eb77577ab5b6bfed5d75bb4013c75aebb5effabadd1b7b7bd777bef7d5a37db6b5b32 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 18353 0x3c07df575bade8eb77577ab5b6bfed5d75bb4013c75aebb5effabadd1b7b7bd777bef7d5a37db6b5b32 = true := by decide +kernel

theorem closed : (searchMode 18353 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary18353
