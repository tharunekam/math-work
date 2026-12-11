import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary18517
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[591]? = some 18517 ∧
    ordinaryCells[591]? = some 0x1b800000000f5aea003aea3d5b6ea3babafefeaed74076babba80f575d6bedfff6a36bebbfd5db40001f6da0f5efaeb5db5800c075bbeeadac1daed756ed756d7da83aeaed075d5daeb7fd40007da800fb575600031b7d47bea81d47beaf0063ed5d5037abdffff575efbf5aea3aeaeedef5ddeef7bead1d7db6b5b35 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 18517 0x1b800000000f5aea003aea3d5b6ea3babafefeaed74076babba80f575d6bedfff6a36bebbfd5db40001f6da0f5efaeb5db5800c075bbeeadac1daed756ed756d7da83aeaed075d5daeb7fd40007da800fb575600031b7d47bea81d47beaf0063ed5d5037abdffff575efbf5aea3aeaeedef5ddeef7bead1d7db6b5b35 = true := by decide +kernel

theorem closed : (searchMode 18517 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary18517
