import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary14969
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[449]? = some 14969 ∧
    ordinaryCells[449]? = some 0x1e03feffabefab76ba0eb53aebfffeffffaaed75aed0075beb5efd6faff5b75b47d5bdbdebbbddef7d5a37db6b5b31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 14969 0x1e03feffabefab76ba0eb53aebfffeffffaaed75aed0075beb5efd6faff5b75b47d5bdbdebbbddef7d5a37db6b5b31 = true := by decide +kernel

theorem closed : (searchMode 14969 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary14969
