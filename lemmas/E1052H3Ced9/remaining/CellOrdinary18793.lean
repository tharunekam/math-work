import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary18793
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[601]? = some 18793 ∧
    ordinaryCells[601]? = some 0x3f5bfd75887abafadd0007463ad1f7adddb449baf5bded5ba80fb5d6dd7aeadb768eb68dbd800dbebb4001d006dbebb5dfe80ebbed6b6ebafaebedbd77d6ffefea0d600c1bbb5bf6baeeffffaddf5fdfd7f5bedef5dde0f5afb47ef6add777ef7f7f5ddfead018ef6fb6fb7ab5b30 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 18793 0x3f5bfd75887abafadd0007463ad1f7adddb449baf5bded5ba80fb5d6dd7aeadb768eb68dbd800dbebb4001d006dbebb5dfe80ebbed6b6ebafaebedbd77d6ffefea0d600c1bbb5bf6baeeffffaddf5fdfd7f5bedef5dde0f5afb47ef6add777ef7f7f5ddfead018ef6fb6fb7ab5b30 = true := by decide +kernel

theorem closed : (searchMode 18793 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary18793
