import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary8209
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[186]? = some 8209 ∧
    ordinaryCells[186]? = some 0x7803a3aeaffebaffeafabbabfeb6daeed6fef6800000eff56bab5a003b401dead6b5a347d775b5bb603efabb5bea3ad1b5d75affb57d5d6ed001f5756bd5e8ebf8ff7fd5d6fa8dbdbdebbbdf7bead007fffdead76f404f7fd7f575dd58fa0dd740076d77460031f5babdbeaf747d75dbaebdab6c6fb6d6bbd5f6d35 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 8209 0x7803a3aeaffebaffeafabbabfeb6daeed6fef6800000eff56bab5a003b401dead6b5a347d775b5bb603efabb5bea3ad1b5d75affb57d5d6ed001f5756bd5e8ebf8ff7fd5d6fa8dbdbdebbbdf7bead007fffdead76f404f7fd7f575dd58fa0dd740076d77460031f5babdbeaf747d75dbaebdab6c6fb6d6bbd5f6d35 = true := by decide +kernel

theorem closed : (searchMode 8209 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary8209
