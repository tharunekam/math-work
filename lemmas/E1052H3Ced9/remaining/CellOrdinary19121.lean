import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary19121
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[610]? = some 19121 ∧
    ordinaryCells[610]? = some 0x3c0007ba3ed7d47f7f51d1bb5b5fdbb5bb5d6bd001ff6bd6bd7dfdd750741d01beb5f5adf5afbd6beb5ebebf41d1d6babaf5fff6add6ed1ff6eebfead1b7b7bd777bef7d5a37db6b5b2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 19121 0x3c0007ba3ed7d47f7f51d1bb5b5fdbb5bb5d6bd001ff6bd6bd7dfdd750741d01beb5f5adf5afbd6beb5ebebf41d1d6babaf5fff6add6ed1ff6eebfead1b7b7bd777bef7d5a37db6b5b2f = true := by decide +kernel

theorem closed : (searchMode 19121 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary19121
