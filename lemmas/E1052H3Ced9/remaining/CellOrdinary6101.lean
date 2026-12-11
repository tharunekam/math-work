import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary6101
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[109]? = some 6101 ∧
    ordinaryCells[109]? = some 0x7bd7aef5800fb475f6d7abebad1d8e8e8dbfebab5d63b4007bd5ef56003a8275d6bae8fafdf57a8e380ebdbbd5b5dfea3feddd07fa3ea37d757fb7fdb5f57a8da701edf56d7d5efbd1dadd5d6debdebbd7bef7fd8efefbfedff7ab41e8f6b7ddbab5b32 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 6101 0x7bd7aef5800fb475f6d7abebad1d8e8e8dbfebab5d63b4007bd5ef56003a8275d6bae8fafdf57a8e380ebdbbd5b5dfea3feddd07fa3ea37d757fb7fdb5f57a8da701edf56d7d5efbd1dadd5d6debdebbd7bef7fd8efefbfedff7ab41e8f6b7ddbab5b32 = true := by decide +kernel

theorem closed : (searchMode 6101 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary6101
