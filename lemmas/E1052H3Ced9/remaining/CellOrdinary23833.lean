import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary23833
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[804]? = some 23833 ∧
    ordinaryCells[804]? = some 0xf01f6badb6fad7ebabaeb5dafabb401f7baffb5ed5d6d1f56bdbdebbbddef7d5a37db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 23833 0xf01f6badb6fad7ebabaeb5dafabb401f7baffb5ed5d6d1f56bdbdebbbddef7d5a37db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 23833 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary23833
