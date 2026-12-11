import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary2969
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[12]? = some 2969 ∧
    ordinaryCells[12]? = some 0xf7b5f6b000078f6fdfb5fba83ed1baed75ba83a0deb1b75aeadd63da0009effaffb5d76eeba8dbeb5eedff6bbbb7bd7bddbfedf63df77bead1af6bfedbab5b2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 2969 0xf7b5f6b000078f6fdfb5fba83ed1baed75ba83a0deb1b75aeadd63da0009effaffb5d76eeba8dbeb5eedff6bbbb7bd7bddbfedf63df77bead1af6bfedbab5b2f = true := by decide +kernel

theorem closed : (searchMode 2969 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary2969
