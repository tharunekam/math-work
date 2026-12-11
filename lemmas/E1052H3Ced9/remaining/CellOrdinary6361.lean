import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary6361
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[119]? = some 6361 ∧
    ordinaryCells[119]? = some 0x76b8037beadebeadb75debbd007daeb7d47ebabea3aebfeafaf7d683ada3df6b1bffebd5ddbefb7aeef77bdf5683b5f6dad76bed32 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 6361 0x76b8037beadebeadb75debbd007daeb7d47ebabea3aebfeafaf7d683ada3df6b1bffebd5ddbefb7aeef77bdf5683b5f6dad76bed32 = true := by decide +kernel

theorem closed : (searchMode 6361 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary6361
