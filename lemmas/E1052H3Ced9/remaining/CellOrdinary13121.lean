import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary13121
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[379]? = some 13121 ∧
    ordinaryCells[379]? = some 0x780c043ae8ddf7bfea3777edf57fdff5ad0c3ae83a3b79dbeadf8dfffebfffeffffaadb768ed6d1b7b7bd777bef7d5a37db6b5b2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 13121 0x780c043ae8ddf7bfea3777edf57fdff5ad0c3ae83a3b79dbeadf8dfffebfffeffffaadb768ed6d1b7b7bd777bef7d5a37db6b5b2b = true := by decide +kernel

theorem closed : (searchMode 13121 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary13121
