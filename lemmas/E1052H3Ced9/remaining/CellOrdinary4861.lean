import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary4861
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[67]? = some 4861 ∧
    ordinaryCells[67]? = some 0x3c0007575d1d5d6dea3efabb5ba83a3b575aebad7fdab75bb40060ea36ffaffb5d76ba8dbdbdebbbdf7bead06fb6d68fd6d77beed30 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 4861 0x3c0007575d1d5d6dea3efabb5ba83a3b575aebad7fdab75bb40060ea36ffaffb5d76ba8dbdbdebbbdf7bead06fb6d68fd6d77beed30 = true := by decide +kernel

theorem closed : (searchMode 4861 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary4861
