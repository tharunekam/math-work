import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary23629
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[795]? = some 23629 ∧
    ordinaryCells[795]? = some 0x1fdfddafb5800fb5d6efad1faeaed75daffa83afab76d001ff6b75b41f56800375aeb5f7df57df7db6f7d5dafeb5dbbb6ffb5f575c76ddeb7fd6fadbdebfbfbbfb6ffb7d8ebfd5bbeef7d5a3dabbb476bb5d777edbab5b2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 23629 0x1fdfddafb5800fb5d6efad1faeaed75daffa83afab76d001ff6b75b41f56800375aeb5f7df57df7db6f7d5dafeb5dbbb6ffb5f575c76ddeb7fd6fadbdebfbfbbfb6ffb7d8ebfd5bbeef7d5a3dabbb476bb5d777edbab5b2c = true := by decide +kernel

theorem closed : (searchMode 23629 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary23629
