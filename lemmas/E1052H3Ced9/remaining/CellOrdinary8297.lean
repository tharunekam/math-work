import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary8297
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[192]? = some 8297 ∧
    ordinaryCells[192]? = some 0x31ba0393df7c7befeaeadb58037befb7d41f7f7f7efeff5ff6aead9e35dfeeaffbfeab6fb5db47b5b46d7b1fa3beb7b5dbbef575c7b5bbaf6efbd7778ebb5fb5bdef7bdbdfead018fb7db77ab5b2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 8297 0x31ba0393df7c7befeaeadb58037befb7d41f7f7f7efeff5ff6aead9e35dfeeaffbfeab6fb5db47b5b46d7b1fa3beb7b5dbbef575c7b5bbaf6efbd7778ebb5fb5bdef7bdbdfead018fb7db77ab5b2c = true := by decide +kernel

theorem closed : (searchMode 8297 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary8297
