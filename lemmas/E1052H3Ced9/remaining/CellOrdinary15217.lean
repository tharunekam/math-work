import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary15217
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[461]? = some 15217 ∧
    ordinaryCells[461]? = some 0x7bd7aef5803efabb5b1301bebeb5ff6adb6ed1f7faf475d6d1b7ebd7bef46ebbaebefb7af7aef5efbdff6faefefbbfef568ef5af41d75d7eb7ddbab5b29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 15217 0x7bd7aef5803efabb5b1301bebeb5ff6adb6ed1f7faf475d6d1b7ebd7bef46ebbaebefb7af7aef5efbdff6faefefbbfef568ef5af41d75d7eb7ddbab5b29 = true := by decide +kernel

theorem closed : (searchMode 15217 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary15217
