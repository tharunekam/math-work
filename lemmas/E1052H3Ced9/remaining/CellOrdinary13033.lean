import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary13033
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[375]? = some 13033 ∧
    ordinaryCells[375]? = some 0xf006d77bb5f7d476bedadebebeb41beed75f47d75baff5ff6add6ed1ff6eebead1b7b7bd777bef7d5a37db6b5b2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 13033 0xf006d77bb5f7d476bedadebebeb41beed75f47d75baff5ff6add6ed1ff6eebead1b7b7bd777bef7d5a37db6b5b2c = true := by decide +kernel

theorem closed : (searchMode 13033 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary13033
