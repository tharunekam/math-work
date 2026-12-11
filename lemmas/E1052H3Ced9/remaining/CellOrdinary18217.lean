import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary18217
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[574]? = some 18217 ∧
    ordinaryCells[574]? = some 0x1e003efabedadd5b1d75ddd5ff6aefafabb41bbbfabada3adedef5ddefbdf57501bedb5f56ed2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 18217 0x1e003efabedadd5b1d75ddd5ff6aefafabb41bbbfabada3adedef5ddefbdf57501bedb5f56ed2c = true := by decide +kernel

theorem closed : (searchMode 18217 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary18217
