import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary8669
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[202]? = some 8669 ∧
    ordinaryCells[202]? = some 0x78003b41bbea0031be3eb46fbed0776f5dbafbfd5f7fd500007e80e8e8c7fbfeffbfeffbababadda00e8ebac001d1d75835ebb7adb137effabfeff7fd5fff7ffd7ffdabb51b7b7bd777bef7d5a37db6b5b31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 8669 0x78003b41bbea0031be3eb46fbed0776f5dbafbfd5f7fd500007e80e8e8c7fbfeffbfeffbababadda00e8ebac001d1d75835ebb7adb137effabfeff7fd5fff7ffd7ffdabb51b7b7bd777bef7d5a37db6b5b31 = true := by decide +kernel

theorem closed : (searchMode 8669 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary8669
