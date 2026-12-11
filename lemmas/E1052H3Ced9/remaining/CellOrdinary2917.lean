import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary2917
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[10]? = some 2917 ∧
    ordinaryCells[10]? = some 0x3c01f7d475f7d68dd75afd00077401dd1df7a8edf7af6eebabeb5b5da3b5ebd1d75b7d7d6fabb6d1ff7fffd775f568dd5ddbdebbbddef7d5a37db6b5b2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 2917 0x3c01f7d475f7d68dd75afd00077401dd1df7a8edf7af6eebabeb5b5da3b5ebd1d75b7d7d6fabb6d1ff7fffd775f568dd5ddbdebbbddef7d5a37db6b5b2a = true := by decide +kernel

theorem closed : (searchMode 2917 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary2917
