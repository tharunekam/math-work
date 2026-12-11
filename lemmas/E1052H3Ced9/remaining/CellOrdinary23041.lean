import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary23041
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[772]? = some 23041 ∧
    ordinaryCells[772]? = some 0xf0077af75beeb7dd76ddd7fd58f5d75ebeffbfab6dda3ed6d1b7b7bd777bef7d5a37db6b5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 23041 0xf0077af75beeb7dd76ddd7fd58f5d75ebeffbfab6dda3ed6d1b7b7bd777bef7d5a37db6b5b2d = true := by decide +kernel

theorem closed : (searchMode 23041 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary23041
