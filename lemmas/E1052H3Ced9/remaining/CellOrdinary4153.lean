import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary4153
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[45]? = some 4153 ∧
    ordinaryCells[45]? = some 0x3c0077efea3a3ab75b7bf6ef7d5db7bbefdfdfd7d5a4e8ebad0007680ed07507475753abaf75fff7ffd56eb768eb68dbdbdebbbdf7beaea037db6beaeaed2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 4153 0x3c0077efea3a3ab75b7bf6ef7d5db7bbefdfdfd7d5a4e8ebad0007680ed07507475753abaf75fff7ffd56eb768eb68dbdbdebbbdf7beaea037db6beaeaed2e = true := by decide +kernel

theorem closed : (searchMode 4153 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary4153
