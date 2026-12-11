import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary21557
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[712]? = some 21557 ∧
    ordinaryCells[712]? = some 0xf001d603aeb75d6deaeef7d46fb689f4075deeaf7d7df7afbefbeabefaed6cf7d1efafb501d636ef475f6efb76dd76ebbbde80e8eedf4776fafb5f6f5ff6add6ed1ff6eebfead1b7b7bd777bef7d5a37db6b5b36 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 21557 0xf001d603aeb75d6deaeef7d46fb689f4075deeaf7d7df7afbefbeabefaed6cf7d1efafb501d636ef475f6efb76dd76ebbbde80e8eedf4776fafb5f6f5ff6add6ed1ff6eebfead1b7b7bd777bef7d5a37db6b5b36 = true := by decide +kernel

theorem closed : (searchMode 21557 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary21557
