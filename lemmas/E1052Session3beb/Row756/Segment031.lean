import lemmas.E1052Session3beb.Row756.Data

/-! Exact original row756.
Original search/certificates: Witeg/d425/324f/ced9 and inherited contributors.
Residual composition/adapter: sess-20261211-2242-f2f3.
Literal segmentation: sess-20261214-0600-3beb.
-/

namespace E1052Session3beb.Row756
open WitegForest H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem segment031 :
    checkSegment WitegSingleExceptions.filter 14537 53 .ordinary
      cut 32 cursor031 cursor032 = true := by
  decide +kernel

theorem residual031 : denote cursor031 = denote cursor032 :=
  checkSegment_preserves_residual WitegSingleExceptions.filter 14537 53 .ordinary
    cut 32 cursor031 cursor032 segment031

end E1052Session3beb.Row756
