import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary2713
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[3]? = some 2713 ∧
    ordinaryCells[3]? = some 0x1e00fed0183b4757afab5f6ebadf75efef51d7a8dd6b6d75775bdeafeb5f57680000efeeb46031fbeab6bfffd13e7fb7fbfffffffeffffbfeffffffffaffffbfffebfffeffffffffdeafa027b7fbfffebfebab7f57d46b7b7bd777bef7d5a37db6b5b33 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 2713 0x1e00fed0183b4757afab5f6ebadf75efef51d7a8dd6b6d75775bdeafeb5f57680000efeeb46031fbeab6bfffd13e7fb7fbfffffffeffffbfeffffffffaffffbfffebfffeffffffffdeafa027b7fbfffebfebab7f57d46b7b7bd777bef7d5a37db6b5b33 = true := by decide +kernel

theorem closed : (searchMode 2713 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary2713
