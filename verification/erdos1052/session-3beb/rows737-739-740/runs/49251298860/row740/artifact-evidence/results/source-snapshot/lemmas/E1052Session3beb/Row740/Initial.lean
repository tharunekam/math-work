import lemmas.E1052Session3beb.Row740.Data

/-! Exact original row740.
Original search/certificates: Witeg/d425/324f/ced9 and inherited contributors.
Residual composition/adapter: sess-20261211-2242-f2f3.
Literal segmentation: sess-20261214-0600-3beb.
-/

namespace E1052Session3beb.Row740
open WitegForest H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem expanded : WitegNumericInstructions.expand (cell >>> 7) = cursor000.2 := by
  decide +kernel

end E1052Session3beb.Row740
