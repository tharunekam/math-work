import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary22669
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[757]? = some 22669 ∧
    ordinaryCells[757]? = some 0xf71bdafb5dafbd401dbd7df68ddaeebeac1faffbfeeadb768fb5b46dedef5ddefbdf57501bedb5f56ed2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 22669 0xf71bdafb5dafbd401dbd7df68ddaeebeac1faffbfeeadb768fb5b46dedef5ddefbdf57501bedb5f56ed2c = true := by decide +kernel

theorem closed : (searchMode 22669 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary22669
