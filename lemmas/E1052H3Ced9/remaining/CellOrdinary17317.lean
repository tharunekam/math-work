import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary17317
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[536]? = some 17317 ∧
    ordinaryCells[536]? = some 0x6e0003ed75b7ebab63aeb7575f56eafdff576da003ada375776eef5ddeef7bead1d7db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 17317 0x6e0003ed75b7ebab63aeb7575f56eafdff576da003ada375776eef5ddeef7bead1d7db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 17317 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary17317
