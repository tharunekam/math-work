import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary16301
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[501]? = some 16301 ∧
    ordinaryCells[501]? = some 0xf1d751ff56b7b57db76d7fdadd58e3eafef57fdaeebaebdbb407fdff577beadbebd07fa3f5afa027bebeb5ffff7fffd56dbb475b46dedef5ddefbdf5683ed1bedb5f56ed2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 16301 0xf1d751ff56b7b57db76d7fdadd58e3eafef57fdaeebaebdbb407fdff577beadbebd07fa3f5afa027bebeb5ffff7fffd56dbb475b46dedef5ddefbdf5683ed1bedb5f56ed2e = true := by decide +kernel

theorem closed : (searchMode 16301 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary16301
