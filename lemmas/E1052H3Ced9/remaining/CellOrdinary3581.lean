import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary3581
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[30]? = some 3581 ∧
    ordinaryCells[30]? = some 0x7fd603adf5bd6e8ebebed47bd5df47ebadbf7ebaddf51dfbf5d6efabfabffefefffb68f001ff7fd5d6c1d7d7d6bfffeffffaac1bebbb5f51bfeffabad75dd7d5da0eb68edbdaeaf6f7aeef77bdf56bad8df6dad76bed2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 3581 0x7fd603adf5bd6e8ebebed47bd5df47ebadbf7ebaddf51dfbf5d6efabfabffefefffb68f001ff7fd5d6c1d7d7d6bfffeffffaac1bebbb5f51bfeffabad75dd7d5da0eb68edbdaeaf6f7aeef77bdf56bad8df6dad76bed2f = true := by decide +kernel

theorem closed : (searchMode 3581 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary3581
