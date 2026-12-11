import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary5869
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[101]? = some 5869 ∧
    ordinaryCells[101]? = some 0xf0075ffff56fbefababfeaeeaeed7d580c6ebad7fdff7fdab6dda3ed6d1b7b7bd777bef7d5a37db6b5b2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 5869 0xf0075ffff56fbefababfeaeeaeed7d580c6ebad7fdff7fdab6dda3ed6d1b7b7bd777bef7d5a37db6b5b2c = true := by decide +kernel

theorem closed : (searchMode 5869 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary5869
