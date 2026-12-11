import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary19841
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[639]? = some 19841 ∧
    ordinaryCells[639]? = some 0x3c007d8df68eda00ef5b7501bab6b6ebd5dbc768c6f477ebdf57c06ebfedf6df506da0375eebef6fb6befdfbd583ae8e8d803afadeb1b7da80307fabeb7d1bfec6ffb1db7fdaff8fd5b7fdbedfb7bfefb7fbfeffb56dbb47df56d1b7b7bd777bef7d5a37db6b5b34 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 19841 0x3c007d8df68eda00ef5b7501bab6b6ebd5dbc768c6f477ebdf57c06ebfedf6df506da0375eebef6fb6befdfbd583ae8e8d803afadeb1b7da80307fabeb7d1bfec6ffb1db7fdaff8fd5b7fdbedfb7bfefb7fbfeffb56dbb47df56d1b7b7bd777bef7d5a37db6b5b34 = true := by decide +kernel

theorem closed : (searchMode 19841 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary19841
