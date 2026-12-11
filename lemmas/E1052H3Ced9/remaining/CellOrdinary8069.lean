import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary8069
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[182]? = some 8069 ∧
    ordinaryCells[182]? = some 0x1dae00fb5d6eac7ebabdadf5f51f5fafabbb41d6d1d7eed7bf7efebdfbf7affffab5ddbeb7deb7dfd7f6ef77bdf568ed7db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 8069 0x1dae00fb5d6eac7ebabdadf5f51f5fafabbb41d6d1d7eed7bf7efebdfbf7affffab5ddbeb7deb7dfd7f6ef77bdf568ed7db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 8069 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary8069
