import PureNumericDefault

/-! Exact inherited H3 row; certificate and original table positions are unchanged. -/
namespace E1052H3Ced9.Ordinary13649
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[400]? = some 13649 ∧
    ordinaryCells[400]? = some 0xf01ff7fd5dadbebad7fffdffff55b6ed1d6d1b7b7bd777bef7d5a37db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 13649 0xf01ff7fd5dadbebad7fffdffff55b6ed1d6d1b7b7bd777bef7d5a37db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 13649 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Ordinary13649
