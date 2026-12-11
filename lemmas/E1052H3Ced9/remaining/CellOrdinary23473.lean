import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary23473
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[787]? = some 23473 ∧
    ordinaryCells[787]? = some 0x3b5c075daeef7a83efabb5b7d75affb56dbefad1d6d1bfebd5ddbefb7aeef77bdf568ed7db6b5b2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 23473 0x3b5c075daeef7a83efabb5b7d75affb56dbefad1d6d1bfebd5ddbefb7aeef77bdf568ed7db6b5b2b = true := by decide +kernel

theorem closed : (searchMode 23473 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary23473
