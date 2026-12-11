import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary10169
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[257]? = some 10169 ∧
    ordinaryCells[257]? = some 0x1e8003a03b5bb5ac6d7a83d75301ddf51d680f5d77c3d75daebfebfffbfffaa00000c00069bffffeffeabaddd01d7fbff7feffdad7680fb5d6deaf5d5b6ed1d6d1b7b1bb75b6c7d7d6db76dbaddbadbb6dd410db5b5db7d6ffbd6debfb5ef5ddf7aeef07b6fbf7bbdfead01b5f6fb6fab5b30 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 10169 0x1e8003a03b5bb5ac6d7a83d75301ddf51d680f5d77c3d75daebfebfffbfffaa00000c00069bffffeffeabaddd01d7fbff7feffdad7680fb5d6deaf5d5b6ed1d6d1b7b1bb75b6c7d7d6db76dbaddbadbb6dd410db5b5db7d6ffbd6debfb5ef5ddf7aeef07b6fbf7bbdfead01b5f6fb6fab5b30 = true := by decide +kernel

theorem closed : (searchMode 10169 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary10169
