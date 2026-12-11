import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary21397
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[704]? = some 21397 ∧
    ordinaryCells[704]? = some 0x7beae00e8ebabed75f6d6fd1def77fd756dbb475b46dedef5ddefbdf57501bedb5f56ed28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 21397 0x7beae00e8ebabed75f6d6fd1def77fd756dbb475b46dedef5ddefbdf57501bedb5f56ed28 = true := by decide +kernel

theorem closed : (searchMode 21397 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary21397
