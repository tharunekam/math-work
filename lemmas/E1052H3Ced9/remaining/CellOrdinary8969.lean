import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary8969
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[217]? = some 8969 ∧
    ordinaryCells[217]? = some 0xea3b5c75d01d7bbbeaea37fd475bfff7fffffffff57eb1ba00ef5afbfad6ef57580ebafb5d758eae8dadb5f6eadb768eb68dbd83add75bb5ddafed7dfb5bed6debbbef5dde0f6ef7ef7b7bfd5a031f6fb6fab5b2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 8969 0xea3b5c75d01d7bbbeaea37fd475bfff7fffffffff57eb1ba00ef5afbfad6ef57580ebafb5d758eae8dadb5f6eadb768eb68dbd83add75bb5ddafed7dfb5bed6debbbef5dde0f6ef7ef7b7bfd5a031f6fb6fab5b2f = true := by decide +kernel

theorem closed : (searchMode 8969 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary8969
