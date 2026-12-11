import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary5501
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[88]? = some 5501 ∧
    ordinaryCells[88]? = some 0x1e3fb5b7bdf7da00fb5d631faea31bdafabb41d6d006f6f6eda3dbaeedff57b5bdbdebbbddef7d5a0fffffaadbae8df6dad7d5f6d2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 5501 0x1e3fb5b7bdf7da00fb5d631faea31bdafabb41d6d006f6f6eda3dbaeedff57b5bdbdebbbddef7d5a0fffffaadbae8df6dad7d5f6d2c = true := by decide +kernel

theorem closed : (searchMode 5501 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary5501
