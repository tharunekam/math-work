import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary10709
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[278]? = some 10709 ∧
    ordinaryCells[278]? = some 0xf001f7d5f6d6c137d58c063abadd741d475efaeafbdb6bb5d75f6affb56377fabb683ada0dbdbdebbbddef7d5a37db6b5b31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 10709 0xf001f7d5f6d6c137d58c063abadd741d475efaeafbdb6bb5d75f6affb56377fabb683ada0dbdbdebbbddef7d5a37db6b5b31 = true := by decide +kernel

theorem closed : (searchMode 10709 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary10709
