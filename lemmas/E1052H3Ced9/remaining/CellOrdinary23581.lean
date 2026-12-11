import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary23581
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[792]? = some 23581 ∧
    ordinaryCells[792]? = some 0xdc001defbeaea00ebbdebbfebfeb5a000fab460dd7d6b5dfffeffffabfed6bf57f6803aedaf5df7ea0368df6bafb6bad7e8ff7fd7575d7fd5db401fad6ef7d5ef5ed41d6e8dd5ddbdebbbddef7d5ff6a037db6bef56ed2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 23581 0xdc001defbeaea00ebbdebbfebfeb5a000fab460dd7d6b5dfffeffffabfed6bf57f6803aedaf5df7ea0368df6bafb6bad7e8ff7fd7575d7fd5db401fad6ef7d5ef5ed41d6e8dd5ddbdebbbddef7d5ff6a037db6bef56ed2f = true := by decide +kernel

theorem closed : (searchMode 23581 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary23581
