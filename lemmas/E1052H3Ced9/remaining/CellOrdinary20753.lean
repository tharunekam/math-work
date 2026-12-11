import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary20753
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[678]? = some 20753 ∧
    ordinaryCells[678]? = some 0x1e037fb6befa8ed7db5eafaeb47db5d4f7fd7fdabd5d6ed1ff6ee80ff404f7fd7fdabeaf51b7b7bd777bef7d5a37db6b5b2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 20753 0x1e037fb6befa8ed7db5eafaeb47db5d4f7fd7fdabd5d6ed1ff6ee80ff404f7fd7fdabeaf51b7b7bd777bef7d5a37db6b5b2e = true := by decide +kernel

theorem closed : (searchMode 20753 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary20753
