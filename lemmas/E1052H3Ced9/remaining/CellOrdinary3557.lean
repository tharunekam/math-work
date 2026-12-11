import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary3557
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[29]? = some 3557 ∧
    ordinaryCells[29]? = some 0xf07d580ef75efdfbd5f7fabeac1df7abeaefeafffbfff6d001f7d5ff6eadf5075db476e0dbbeaffbfeabeaef5ebeaed075b476babdbdebbbddef7d5d41d637ebda9ed6ed1bedb5f56ed30 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 3557 0xf07d580ef75efdfbd5f7fabeac1df7abeaefeafffbfff6d001f7d5ff6eadf5075db476e0dbbeaffbfeabeaef5ebeaed075b476babdbdebbbddef7d5d41d637ebda9ed6ed1bedb5f56ed30 = true := by decide +kernel

theorem closed : (searchMode 3557 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary3557
