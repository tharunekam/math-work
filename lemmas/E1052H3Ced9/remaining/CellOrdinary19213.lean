import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary19213
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[613]? = some 19213 ∧
    ordinaryCells[613]? = some 0xf001d18f80fabeafbb46ebb75ff576d75f5d680c6ebad1f5d7afabfefaf7fdf7a837aeb5aed7d5da0ffbff57df56d1f56bdbdebbbddef7d5a37db6b5b2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 19213 0xf001d18f80fabeafbb46ebb75ff576d75f5d680c6ebad1f5d7afabfefaf7fdf7a837aeb5aed7d5da0ffbff57df56d1f56bdbdebbbddef7d5a37db6b5b2c = true := by decide +kernel

theorem closed : (searchMode 19213 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary19213
