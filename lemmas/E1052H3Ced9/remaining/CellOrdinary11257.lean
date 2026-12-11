import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary11257
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[299]? = some 11257 ∧
    ordinaryCells[299]? = some 0x77dd5f57ddafaffeffeaeddbffefeaf7d7dd7aeb7ac01fdaeb6fd756ddaf68edb40636375d6a6f6d1d6d1bab837b6bdf6f7a0e8eb75ef6bbdf7d5ddebbbdf6bdfdef7fd8ffab6eb5dfbeffb7fdead07a0375b41c7476ed6ddeafabeedbab5b2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 11257 0x77dd5f57ddafaffeffeaeddbffefeaf7d7dd7aeb7ac01fdaeb6fd756ddaf68edb40636375d6a6f6d1d6d1bab837b6bdf6f7a0e8eb75ef6bbdf7d5ddebbbdf6bdfdef7fd8ffab6eb5dfbeffb7fdead07a0375b41c7476ed6ddeafabeedbab5b2a = true := by decide +kernel

theorem closed : (searchMode 11257 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary11257
