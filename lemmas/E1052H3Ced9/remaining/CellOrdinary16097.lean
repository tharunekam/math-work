import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary16097
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[494]? = some 16097 ∧
    ordinaryCells[494]? = some 0x3c01b77bea3b51f57d5bd7da375eb77aeaebb5b6eb7bebab6daffbfebab6dda3bd6d1b7b7bd777bef7d5a37db6b5b36 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 16097 0x3c01b77bea3b51f57d5bd7da375eb77aeaebb5b6eb7bebab6daffbfebab6dda3bd6d1b7b7bd777bef7d5a37db6b5b36 = true := by decide +kernel

theorem closed : (searchMode 16097 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary16097
