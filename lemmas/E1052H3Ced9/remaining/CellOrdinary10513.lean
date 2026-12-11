import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary10513
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[271]? = some 10513 ∧
    ordinaryCells[271]? = some 0x1e003efabedad83fd75faebabfed5bbeaf5f57683ada3b6babdbdebbbddef7d5a37db6b5b29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 10513 0x1e003efabedad83fd75faebabfed5bbeaf5f57683ada3b6babdbdebbbddef7d5a37db6b5b29 = true := by decide +kernel

theorem closed : (searchMode 10513 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary10513
