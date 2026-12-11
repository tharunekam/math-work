import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary18049
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[566]? = some 18049 ∧
    ordinaryCells[566]? = some 0x780000ddaf47df575bd41eaf5ff6ad75bb4013c1d4f7fd5d1ff5ff6b7b6bd46dedef5ddefbdf57501bedb5f56ed2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 18049 0x780000ddaf47df575bd41eaf5ff6ad75bb4013c1d4f7fd5d1ff5ff6b7b6bd46dedef5ddefbdf57501bedb5f56ed2c = true := by decide +kernel

theorem closed : (searchMode 18049 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary18049
