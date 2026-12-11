import PureNumericDefault

namespace E1052H3Ced9.Remaining.SixHoles21589
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : sixHoleRows[64]? = some 21589 ∧
    sixHolesCells[64]? = some 0xf1d5e803df7daeebaeebea3adaedaeddd683f5ff7fdd47d7576b5dafabb40001b7683b6bb57bdadf5d76b6dd5bbb5837fafefeabed6d1f56bdbdebbbddef7d5ff6a037db6bef56ed38 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .sixHoles 21589 0xf1d5e803df7daeebaeebea3adaedaeddd683f5ff7fdd47d7576b5dafabb40001b7683b6bb57bdadf5d76b6dd5bbb5837fafefeabed6d1f56bdbdebbbddef7d5ff6a037db6bef56ed38 = true := by decide +kernel

theorem closed : (searchMode 21589 53 .sixHoles).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.SixHoles21589
