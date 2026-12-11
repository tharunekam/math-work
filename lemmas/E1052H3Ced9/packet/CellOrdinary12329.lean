import PureNumericDefault

/-! Exact inherited H3 row; certificate and original table positions are unchanged. -/
namespace E1052H3Ced9.Ordinary12329
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[343]? = some 12329 ∧
    ordinaryCells[343]? = some 0x780ffbfeaeb75faffffbfffeabaeb7683add1b7b7bd777bef7d5a37db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 12329 0x780ffbfeaeb75faffffbfffeabaeb7683add1b7b7bd777bef7d5a37db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 12329 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Ordinary12329
