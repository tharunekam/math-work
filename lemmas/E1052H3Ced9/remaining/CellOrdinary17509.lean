import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary17509
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[546]? = some 17509 ∧
    ordinaryCells[546]? = some 0xc6e80003a31efdfbd7fd560003efabadba375adb5d5b7fd5db40075b46eaeec01debaf5680f575ff5bf77ebfeaeafed00075efd5fd5631bdfabbbd5daf5eddf7aeef1dff55bdef7bdbdfead01d1f6fb6fab5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 17509 0xc6e80003a31efdfbd7fd560003efabadba375adb5d5b7fd5db40075b46eaeec01debaf5680f575ff5bf77ebfeaeafed00075efd5fd5631bdfabbbd5daf5eddf7aeef1dff55bdef7bdbdfead01d1f6fb6fab5b2d = true := by decide +kernel

theorem closed : (searchMode 17509 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary17509
