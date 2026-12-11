import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary9337
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[228]? = some 9337 ∧
    ordinaryCells[228]? = some 0xeb803efa83a8ed76b7506376bb5affb56e8edaffffaafbfaeebbd7adaedb475b46ed5ddbbb7aeef77bdf568ed7db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 9337 0xeb803efa83a8ed76b7506376bb5affb56e8edaffffaafbfaeebbd7adaedb475b46ed5ddbbb7aeef77bdf568ed7db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 9337 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary9337
