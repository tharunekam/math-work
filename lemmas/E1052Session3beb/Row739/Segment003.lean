import lemmas.E1052Session3beb.Row739.Data

/-! Exact original row739.
Original search/certificates: Witeg/d425/324f/ced9 and inherited contributors.
Residual composition/adapter: sess-20261211-2242-f2f3.
Literal segmentation: sess-20261214-0600-3beb.
-/

namespace E1052Session3beb.Row739
open WitegForest H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem segment003 :
    checkSegment WitegSingleExceptions.filter 23893 53 .ordinary
      cut 32 cursor003 cursor004 = true := by
  decide +kernel

theorem residual003 : denote cursor003 = denote cursor004 :=
  checkSegment_preserves_residual WitegSingleExceptions.filter 23893 53 .ordinary
    cut 32 cursor003 cursor004 segment003

end E1052Session3beb.Row739
