import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary11969
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[325]? = some 11969 ∧
    ordinaryCells[325]? = some 0x3c07df576b631baeb5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 11969 0x3c07df576b631baeb5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b29 = true := by decide +kernel

theorem closed : (searchMode 11969 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary11969
