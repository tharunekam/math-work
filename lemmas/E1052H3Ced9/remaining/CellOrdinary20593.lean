import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary20593
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[673]? = some 20593 ∧
    ordinaryCells[673]? = some 0x1ffefeffeafa80087ed6feadd6ee80fffad76800fb5d6c7ebab1bfeaeda0eb6836f6f5ebbb1febaddd76ffaddbd7f6bdbdf7aeef07feadb7def7bbdfead018df6fb6fab5b29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 20593 0x1ffefeffeafa80087ed6feadd6ee80fffad76800fb5d6c7ebab1bfeaeda0eb6836f6f5ebbb1febaddd76ffaddbd7f6bdbdf7aeef07feadb7def7bbdfead018df6fb6fab5b29 = true := by decide +kernel

theorem closed : (searchMode 20593 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary20593
