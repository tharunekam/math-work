import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary4597
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[61]? = some 4597 ∧
    ordinaryCells[61]? = some 0xf001dae8fad1befb53d7eb75f7d583f475d6fbbfeffbab6c7aff5ff6b6edfb68fbeada31bd76d776ef7dfaeef77bdf568ed7db6b5b2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 4597 0xf001dae8fad1befb53d7eb75f7d583f475d6fbbfeffbab6c7aff5ff6b6edfb68fbeada31bd76d776ef7dfaeef77bdf568ed7db6b5b2e = true := by decide +kernel

theorem closed : (searchMode 4597 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary4597
