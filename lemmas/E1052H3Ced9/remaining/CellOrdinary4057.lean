import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary4057
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[42]? = some 4057 ∧
    ordinaryCells[42]? = some 0x3c07daeb7d5faeafabadd7d5eda3ff5ed75bea377fadaeedf5befd777bb7bdf568ed7db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 4057 0x3c07daeb7d5faeafabadd7d5eda3ff5ed75bea377fadaeedf5befd777bb7bdf568ed7db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 4057 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary4057
