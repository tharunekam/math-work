import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary7349
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[158]? = some 7349 ∧
    ordinaryCells[158]? = some 0x76b803fb5d63ea3ed751f575ebea0f7aeb7bbfabaebf57d5dda0fbd5d6fa8ed1d780ebb5af83f5adf1d7a07dad6fbadaf75bdfb5ffff56bb76fbd63dfb5befebfb77bb7bdf568ed7db6b5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 7349 0x76b803fb5d63ea3ed751f575ebea0f7aeb7bbfabaebf57d5dda0fbd5d6fa8ed1d780ebb5af83f5adf1d7a07dad6fbadaf75bdfb5ffff56bb76fbd63dfb5befebfb77bb7bdf568ed7db6b5b2d = true := by decide +kernel

theorem closed : (searchMode 7349 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary7349
