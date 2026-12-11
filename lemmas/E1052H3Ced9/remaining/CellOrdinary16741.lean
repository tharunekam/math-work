import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary16741
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[519]? = some 16741 ∧
    ordinaryCells[519]? = some 0x6e0003abededdddfeaeba83feaeb5d6beb6b6d7fffdffff55f5ffff55aed7d7fabb68003feffb5d6d1f57fffd6aeedef5ddeef7bead1d7db6b5b36 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 16741 0x6e0003abededdddfeaeba83feaeb5d6beb6b6d7fffdffff55f5ffff55aed7d7fabb68003feffb5d6d1f57fffd6aeedef5ddeef7bead1d7db6b5b36 = true := by decide +kernel

theorem closed : (searchMode 16741 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary16741
