import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary11321
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[302]? = some 11321 ∧
    ordinaryCells[302]? = some 0x1b80003a3ebad7e800fb5ea3df5f6aeb60e37aeac6effff576d0001e8fd5d77af541d75a0dd5ddbdebbbddef7d5a37db6b5b2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 11321 0x1b80003a3ebad7e800fb5ea3df5f6aeb60e37aeac6effff576d0001e8fd5d77af541d75a0dd5ddbdebbbddef7d5a37db6b5b2c = true := by decide +kernel

theorem closed : (searchMode 11321 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary11321
