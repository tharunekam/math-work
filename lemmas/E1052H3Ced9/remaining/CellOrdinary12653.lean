import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary12653
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[358]? = some 12653 ∧
    ordinaryCells[358]? = some 0x3c01ebfdff54e83b5aeb5f7d4768dac1d6befaa3b75775776beddaea0e0375d683bed47475d5babfd75feffaeadd6ed1ff6eebead1b7b7bd777bef7d5a37db6b5b32 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 12653 0x3c01ebfdff54e83b5aeb5f7d4768dac1d6befaa3b75775776beddaea0e0375d683bed47475d5babfd75feffaeadd6ed1ff6eebead1b7b7bd777bef7d5a37db6b5b32 = true := by decide +kernel

theorem closed : (searchMode 12653 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary12653
