import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary17669
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[551]? = some 17669 ∧
    ordinaryCells[551]? = some 0x3183dafd5bebed7bfa0f47ff5fd6fabb76d7747aefd756f5803efabb5b18dd75aead8ebada3b6d01d6d1bb571aefb75d7b7a03776bdadb7b5d8f5f57df5776f5c76bb5dbad7daf5dfdfedeffb1d5dd7bef7fdbfef5683baed7ddbebab5b2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 17669 0x3183dafd5bebed7bfa0f47ff5fd6fabb76d7747aefd756f5803efabb5b18dd75aead8ebada3b6d01d6d1bb571aefb75d7b7a03776bdadb7b5d8f5f57df5776f5c76bb5dbad7daf5dfdfedeffb1d5dd7bef7fdbfef5683baed7ddbebab5b2b = true := by decide +kernel

theorem closed : (searchMode 17669 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary17669
