import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary15241
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[463]? = some 15241 ∧
    ordinaryCells[463]? = some 0x780ffbfeafbeadf543375ffff6afabadda003ac76eb686eb7b7af7abadf51b7b7bd777bef7d5a37db6b5b2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 15241 0x780ffbfeafbeadf543375ffff6afabadda003ac76eb686eb7b7af7abadf51b7b7bd777bef7d5a37db6b5b2c = true := by decide +kernel

theorem closed : (searchMode 15241 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary15241
