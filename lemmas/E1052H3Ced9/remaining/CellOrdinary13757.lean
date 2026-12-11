import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary13757
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[406]? = some 13757 ∧
    ordinaryCells[406]? = some 0xdc01d01fffeffffabbdf5756869ebaffffffffbfffffffeab6ffabb4001db7d1f5c063adb7fd7fdff6bdeabb476b68dd5ddbdebbbddef7d5a37db6b5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 13757 0xdc01d01fffeffffabbdf5756869ebaffffffffbfffffffeab6ffabb4001db7d1f5c063adb7fd7fdff6bdeabb476b68dd5ddbdebbbddef7d5a37db6b5b2d = true := by decide +kernel

theorem closed : (searchMode 13757 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary13757
