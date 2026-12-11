import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary9257
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[226]? = some 9257 ∧
    ordinaryCells[226]? = some 0x3b5c0000775ed741dfb7dabd7edf51f6fafaeb7b5d47df576b75077dafb5affb56ebed063683d8f5b7d5bb5ddf5a0f5f51ed7fadfed75edaea37df7faf5776ef7df5ebdbbdb7bdf568ed7db6b5b31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 9257 0x3b5c0000775ed741dfb7dabd7edf51f6fafaeb7b5d47df576b75077dafb5affb56ebed063683d8f5b7d5bb5ddf5a0f5f51ed7fadfed75edaea37df7faf5776ef7df5ebdbbdb7bdf568ed7db6b5b31 = true := by decide +kernel

theorem closed : (searchMode 9257 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary9257
