import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary16661
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[517]? = some 16661 ∧
    ordinaryCells[517]? = some 0x438003add68efaeb5dba31d75aed7a03ed75bae8daf5d5d75bb4004924f5d6e8dbdbdebbbdf563f56fed1d1bad6f5ddbef7d5a31f6c7dad756ed2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 16661 0x438003add68efaeb5dba31d75aed7a03ed75bae8daf5d5d75bb4004924f5d6e8dbdbdebbbdf563f56fed1d1bad6f5ddbef7d5a31f6c7dad756ed2c = true := by decide +kernel

theorem closed : (searchMode 16661 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary16661
