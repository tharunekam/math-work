import lemmas.E1052Session3beb.Row640.Data

/-! Exact original row640.
Original search/certificates: Witeg/d425/324f/ced9 and inherited contributors.
Residual composition/adapter: sess-20261211-2242-f2f3.
Literal segmentation: sess-20261214-0600-3beb.
-/

namespace E1052Session3beb.Row640
open WitegForest H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem segment018 :
    checkSegment WitegSingleExceptions.filter 21841 53 .ordinary
      cut 32 cursor018 cursor019 = true := by
  decide +kernel

theorem residual018 : denote cursor018 = denote cursor019 :=
  checkSegment_preserves_residual WitegSingleExceptions.filter 21841 53 .ordinary
    cut 32 cursor018 cursor019 segment018

end E1052Session3beb.Row640
