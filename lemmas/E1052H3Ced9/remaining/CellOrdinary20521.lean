import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary20521
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[670]? = some 20521 ∧
    ordinaryCells[670]? = some 0x7bdafb58000c1d10275c759b73fdff7fd47aeebb7baffffbfffeeac1b6daf47fffffffbfffffffeffffbfffeab6c6ed01f6b68d8dd6f5ed6bddbfed00013badfaddafa3b7bf577abd1bf5a26ff7fd7d6bedff575ff6afa8f7d75efae3df5f6edf5ff7fdd5eafac1fafadf75baf76b6f7af7bb7fdbec7beef7d5a0ded75fedbab5b31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 20521 0x7bdafb58000c1d10275c759b73fdff7fd47aeebb7baffffbfffeeac1b6daf47fffffffbfffffffeffffbfffeab6c6ed01f6b68d8dd6f5ed6bddbfed00013badfaddafa3b7bf577abd1bf5a26ff7fd7d6bedff575ff6afa8f7d75efae3df5f6edf5ff7fdd5eafac1fafadf75baf76b6f7af7bb7fdbec7beef7d5a0ded75fedbab5b31 = true := by decide +kernel

theorem closed : (searchMode 20521 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary20521
