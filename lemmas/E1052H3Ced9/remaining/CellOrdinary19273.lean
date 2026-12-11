import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary19273
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[615]? = some 19273 ∧
    ordinaryCells[615]? = some 0x74007d5f46fea8ffebfffab5bfdfeab74010f5f5f7d5f6feddd5637bdeaeda03ed75b7ebab6dda3ada36f603aeb7576b6f41d6ed136d6b6fabbd75ebfb5ef5ddf7aeef07b6ef7ef77bfd5a031f6fb6fab5b2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 19273 0x74007d5f46fea8ffebfffab5bfdfeab74010f5f5f7d5f6feddd5637bdeaeda03ed75b7ebab6dda3ada36f603aeb7576b6f41d6ed136d6b6fabbd75ebfb5ef5ddf7aeef07b6ef7ef77bfd5a031f6fb6fab5b2c = true := by decide +kernel

theorem closed : (searchMode 19273 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary19273
