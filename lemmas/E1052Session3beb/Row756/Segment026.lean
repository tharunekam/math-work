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

theorem segment026 :
    checkSegment WitegSingleExceptions.filter 14537 53 .ordinary
      cut 32 cursor026 cursor027 = true := by
  decide +kernel

theorem residual026 : denote cursor026 = denote cursor027 :=
  checkSegment_preserves_residual WitegSingleExceptions.filter 14537 53 .ordinary
    cut 32 cursor026 cursor027 segment026

end E1052Session3beb.Row756
