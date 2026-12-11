import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary9041
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[219]? = some 9041 ∧
    ordinaryCells[219]? = some 0x3c001eeaed0756dbd1dbdaeeedf7d4756bbaf6b8deefafb6bbdf518c76efab6bab580fbba83a3aed76eedf6eff7fdff6afb56fafbeaeda0cdddef5f7d5b475bdbdebbbddef7d5a37db6b5b31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 9041 0x3c001eeaed0756dbd1dbdaeeedf7d4756bbaf6b8deefafb6bbdf518c76efab6bab580fbba83a3aed76eedf6eff7fdff6afb56fafbeaeda0cdddef5f7d5b475bdbdebbbddef7d5a37db6b5b31 = true := by decide +kernel

theorem closed : (searchMode 9041 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary9041
