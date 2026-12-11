import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary18973
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[605]? = some 18973 ∧
    ordinaryCells[605]? = some 0x7ffabadeeefd5ba00fa375ffad7adafadb401f68eb75a3f5d5d76beaed075d7fdad1f56f60e8eb741ebebd075f5bb5ebfb5ddebbbef5dde0f6ef7ef77bfd5a031f6fb6fab5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 18973 0x7ffabadeeefd5ba00fa375ffad7adafadb401f68eb75a3f5d5d76beaed075d7fdad1f56f60e8eb741ebebd075f5bb5ebfb5ddebbbef5dde0f6ef7ef77bfd5a031f6fb6fab5b28 = true := by decide +kernel

theorem closed : (searchMode 18973 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary18973
