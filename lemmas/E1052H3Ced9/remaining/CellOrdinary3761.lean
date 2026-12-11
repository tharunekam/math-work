import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary3761
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[34]? = some 3761 ∧
    ordinaryCells[34]? = some 0x1e03d741d1375ff7fd5f6f7b5d75d7fdb5d7e8ffff7fffd7fffdabaeb7683bd7d5d1b7b7bd777bef7d5a37db6b5b35 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 3761 0x1e03d741d1375ff7fd5f6f7b5d75d7fdb5d7e8ffff7fffd7fffdabaeb7683bd7d5d1b7b7bd777bef7d5a37db6b5b35 = true := by decide +kernel

theorem closed : (searchMode 3761 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary3761
