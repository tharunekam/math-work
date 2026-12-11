import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary24709
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[837]? = some 24709 ∧
    ordinaryCells[837]? = some 0xf01dbd5d1ba83bbafaf5746eaf00075d01d75d58dd7abd7ffeaef5fda8003ed1dabb5d75bb7f5a0fabeaf5d5d7ad776bfeaeda03ff5ff6aedd5d75afb47d5af6f7aeef77bdf57501bedb5f56ed2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 24709 0xf01dbd5d1ba83bbafaf5746eaf00075d01d75d58dd7abd7ffeaef5fda8003ed1dabb5d75bb7f5a0fabeaf5d5d7ad776bfeaeda03ff5ff6aedd5d75afb47d5af6f7aeef77bdf57501bedb5f56ed2a = true := by decide +kernel

theorem closed : (searchMode 24709 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary24709
