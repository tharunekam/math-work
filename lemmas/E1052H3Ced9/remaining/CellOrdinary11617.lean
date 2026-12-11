import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary11617
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[310]? = some 11617 ∧
    ordinaryCells[310]? = some 0x1e00f406ebaeb7d9dbef75bfffd47775375eeff57dfeffaffffbfffea8f51000c0e8f40183d701bb1ebb06eddebb376ef7affffffffbfffffffea8df5f57683fffffffedd4018ddb6edb4eef86376dbb6dfbfc6f6f6ffffffff5ffffffff7fffffffd57d5ea3b5bdbdebbbddef7d5a37db6b5b2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 11617 0x1e00f406ebaeb7d9dbef75bfffd47775375eeff57dfeffaffffbfffea8f51000c0e8f40183d701bb1ebb06eddebb376ef7affffffffbfffffffea8df5f57683fffffffedd4018ddb6edb4eef86376dbb6dfbfc6f6f6ffffffff5ffffffff7fffffffd57d5ea3b5bdbdebbbddef7d5a37db6b5b2f = true := by decide +kernel

theorem closed : (searchMode 11617 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary11617
