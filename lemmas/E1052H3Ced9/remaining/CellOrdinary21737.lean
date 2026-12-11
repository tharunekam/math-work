import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary21737
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[722]? = some 21737 ∧
    ordinaryCells[722]? = some 0x1e000ddefdbededf777bfd5dddbf6fbd5d5a1e83b5d6bfffeffffaadb768ed6d1b7b7bd777bef7d5a37db6b5b2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 21737 0x1e000ddefdbededf777bfd5dddbf6fbd5d5a1e83b5d6bfffeffffaadb768ed6d1b7b7bd777bef7d5a37db6b5b2a = true := by decide +kernel

theorem closed : (searchMode 21737 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary21737
