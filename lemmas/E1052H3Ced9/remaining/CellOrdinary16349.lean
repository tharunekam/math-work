import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary16349
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[503]? = some 16349 ∧
    ordinaryCells[503]? = some 0x76b800fb7d68ed7dad800ed1bebed6edaebb58375d6d7affbfebab77fd5f5eda0ef5b5f6eedf5637d5ddbefb7aeef77bdf568ed7db6b5b2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 16349 0x76b800fb7d68ed7dad800ed1bebed6edaebb58375d6d7affbfebab77fd5f5eda0ef5b5f6eedf5637d5ddbefb7aeef77bdf568ed7db6b5b2e = true := by decide +kernel

theorem closed : (searchMode 16349 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary16349
