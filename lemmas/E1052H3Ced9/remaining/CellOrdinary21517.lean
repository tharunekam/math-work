import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary21517
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[709]? = some 21517 ∧
    ordinaryCells[709]? = some 0x3ded7dac00004eba8fd6eafd0001faa0f57af7f506feddb407f5d6038ffabfabe3bd1f5dad6efeb5fd5f77d46ef5d775ff575007d5da0f5adaf5fd7bfefbfefbfeead758f6800027a04d77fd01dd756dede3fdff7fdff6bfb5fffdb5d46df7ed6bddbfed6fadf7adbdebdeedff6fb1efbbdf568ebdadfedbab5b32 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 21517 0x3ded7dac00004eba8fd6eafd0001faa0f57af7f506feddb407f5d6038ffabfabe3bd1f5dad6efeb5fd5f77d46ef5d775ff575007d5da0f5adaf5fd7bfefbfefbfeead758f6800027a04d77fd01dd756dede3fdff7fdff6bfb5fffdb5d46df7ed6bddbfed6fadf7adbdebdeedff6fb1efbbdf568ebdadfedbab5b32 = true := by decide +kernel

theorem closed : (searchMode 21517 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary21517
