import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary15149
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[458]? = some 15149 ∧
    ordinaryCells[458]? = some 0x1dae000dd1d77d5df50075a3b46eb76d0077dd75b1fafab77fd5f5efad075b47d7dbab1bffebd5ddbefb7aeef77bdf568ed7db6b5b2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 15149 0x1dae000dd1d77d5df50075a3b46eb76d0077dd75b1fafab77fd5f5efad075b47d7dbab1bffebd5ddbefb7aeef77bdf568ed7db6b5b2a = true := by decide +kernel

theorem closed : (searchMode 15149 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary15149
