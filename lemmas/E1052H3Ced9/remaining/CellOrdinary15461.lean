import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary15461
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[470]? = some 15461 ∧
    ordinaryCells[470]? = some 0x1e0eb0076ed6d7b75dbfabaf5d1e803aef46de8eef75ddeaf7aebd7adfdfedf7501f7d5d6dfaffb56dbb475b46dedef5ddefbdf57501d831bb5eed1bedb5f56ed2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 15461 0x1e0eb0076ed6d7b75dbfabaf5d1e803aef46de8eef75ddeaf7aebd7adfdfedf7501f7d5d6dfaffb56dbb475b46dedef5ddefbdf57501d831bb5eed1bedb5f56ed2a = true := by decide +kernel

theorem closed : (searchMode 15461 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary15461
