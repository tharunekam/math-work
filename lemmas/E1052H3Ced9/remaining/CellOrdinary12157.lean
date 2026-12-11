import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary12157
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[336]? = some 12157 ∧
    ordinaryCells[336]? = some 0xf7af5deb007bef7fd5dbdf5756861baffffbfffeab6c7683a38e0e0003ffed5aebabaf6b6bbfd476b68da70747adadafabdf7a3b58ed6debdebbd7bef7fd8efefbfedff7ab41e8f6b7ddbab5b34 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 12157 0xf7af5deb007bef7fd5dbdf5756861baffffbfffeab6c7683a38e0e0003ffed5aebabaf6b6bbfd476b68da70747adadafabdf7a3b58ed6debdebbd7bef7fd8efefbfedff7ab41e8f6b7ddbab5b34 = true := by decide +kernel

theorem closed : (searchMode 12157 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary12157
