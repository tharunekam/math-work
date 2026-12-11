import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary13633
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[399]? = some 13633 ∧
    ordinaryCells[399]? = some 0x4ed706df6b60ebdaedaebd7adfded00060fadbaeb1efbed6b75ac6eed741f6baf5defaeb777d75f7df6fbeadfb57a37440ebbb06efa8ffedf6d6c000768ed77d5baf46ff7bbdeffa0c6df7dbfeffdab6dda3febbfaffffab46dedef5dde2776f7b77bef7d5a31b443b7dfb5d5b7db7db6b5b37 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 13633 0x4ed706df6b60ebdaedaebd7adfded00060fadbaeb1efbed6b75ac6eed741f6baf5defaeb777d75f7df6fbeadfb57a37440ebbb06efa8ffedf6d6c000768ed77d5baf46ff7bbdeffa0c6df7dbfeffdab6dda3febbfaffffab46dedef5dde2776f7b77bef7d5a31b443b7dfb5d5b7db7db6b5b37 = true := by decide +kernel

theorem closed : (searchMode 13633 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary13633
