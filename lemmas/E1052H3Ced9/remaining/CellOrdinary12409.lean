import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary12409
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[346]? = some 12409 ∧
    ordinaryCells[346]? = some 0x78003ebeaddd5dda0fabaeddbdefabefa800031bfdff57fdab7d76befad60febeb5dabebbbf7d075baffb076b75d7fdbedbedfebfed5beffabd1d76edf576da0ffb775f568fb6d75776eef5ddeef7bead1d7db6b5b32 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 12409 0x78003ebeaddd5dda0fabaeddbdefabefa800031bfdff57fdab7d76befad60febeb5dabebbbf7d075baffb076b75d7fdbedbedfebfed5beffabd1d76edf576da0ffb775f568fb6d75776eef5ddeef7bead1d7db6b5b32 = true := by decide +kernel

theorem closed : (searchMode 12409 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary12409
