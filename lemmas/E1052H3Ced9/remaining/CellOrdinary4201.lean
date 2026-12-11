import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary4201
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[46]? = some 4201 ∧
    ordinaryCells[46]? = some 0xdc07df57db580fabaf5d7d5bad7abbbabfed476eed6ef56d0018f4063df7d41e8f7d7dabed75af7d5f576803bbf80efafb56eef7bfea3bfddfeffaaeb68edbfd5d5ddbdebbbddef7d5a37db6b5b33 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 4201 0xdc07df57db580fabaf5d7d5bad7abbbabfed476eed6ef56d0018f4063df7d41e8f7d7dabed75af7d5f576803bbf80efafb56eef7bfea3bfddfeffaaeb68edbfd5d5ddbdebbbddef7d5a37db6b5b33 = true := by decide +kernel

theorem closed : (searchMode 4201 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary4201
