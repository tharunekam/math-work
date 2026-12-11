import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary16937
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[523]? = some 16937 ∧
    ordinaryCells[523]? = some 0xf00006037c1b3df51d0075aed01daf83aed75a76efaffbff6afbdbafbabf401f7a8df51d41d7d5fabd1fffeffbfffed5f6bbabeb5aed00001ff5d1ff7fdff6bfeddd7d5ff7b5d751d5bdbdebbbddef7d5a37db6b5b2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 16937 0xf00006037c1b3df51d0075aed01daf83aed75a76efaffbff6afbdbafbabf401f7a8df51d41d7d5fabd1fffeffbfffed5f6bbabeb5aed00001ff5d1ff7fdff6bfeddd7d5ff7b5d751d5bdbdebbbddef7d5a37db6b5b2a = true := by decide +kernel

theorem closed : (searchMode 16937 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary16937
