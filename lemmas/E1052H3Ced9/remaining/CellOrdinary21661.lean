import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary21661
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[718]? = some 21661 ∧
    ordinaryCells[718]? = some 0x3b5c13ead680000ddeb7af77d5d7476daf51f6aeebdae8edaeba800fbeaed6eadf5ad8c7b1edd5ff6adb5dafabb5efad07dfd7aaeb68fabeff5eaeedf7df5ebdbbddef7d5d4076bedb5f56ed2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 21661 0x3b5c13ead680000ddeb7af77d5d7476daf51f6aeebdae8edaeba800fbeaed6eadf5ad8c7b1edd5ff6adb5dafabb5efad07dfd7aaeb68fabeff5eaeedf7df5ebdbbddef7d5d4076bedb5f56ed2d = true := by decide +kernel

theorem closed : (searchMode 21661 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary21661
