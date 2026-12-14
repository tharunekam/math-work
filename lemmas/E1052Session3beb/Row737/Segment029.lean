import lemmas.E1052Session3beb.Row737.Data

/-! Exact original row737.
Original search/certificates: Witeg/d425/324f/ced9 and inherited contributors.
Residual composition/adapter: sess-20261211-2242-f2f3.
Literal segmentation: sess-20261214-0600-3beb.
-/

namespace E1052Session3beb.Row737
open WitegForest H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem segment029 :
    checkSegment WitegSingleExceptions.filter 10597 53 .ordinary
      cut 32 cursor029 cursor030 = true := by
  decide +kernel

theorem residual029 : denote cursor029 = denote cursor030 :=
  checkSegment_preserves_residual WitegSingleExceptions.filter 10597 53 .ordinary
    cut 32 cursor029 cursor030 segment029

end E1052Session3beb.Row737
