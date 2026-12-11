import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary24137
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[822]? = some 24137 ∧
    ordinaryCells[822]? = some 0xf001d7df576bac06375d6baf7d75603df51d75d75daebbafabb41d6d1db7daf6babdbdebbbddef7d5a37db6b5b2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 24137 0xf001d7df576bac06375d6baf7d75603df51d75d75daebbafabb41d6d1db7daf6babdbdebbbddef7d5a37db6b5b2a = true := by decide +kernel

theorem closed : (searchMode 24137 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary24137
