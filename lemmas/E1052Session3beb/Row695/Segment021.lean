import lemmas.E1052Session3beb.Row695.Data

/-! Exact original row695.
Original search/certificates: Witeg/d425/324f/ced9 and inherited contributors.
Residual composition/adapter: sess-20261211-2242-f2f3.
Literal segmentation: sess-20261214-0600-3beb.
-/

namespace E1052Session3beb.Row695
open WitegForest H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem segment021 :
    checkSegment WitegSingleExceptions.filter 10453 53 .ordinary
      cut 32 cursor021 cursor022 = true := by
  decide +kernel

theorem residual021 : denote cursor021 = denote cursor022 :=
  checkSegment_preserves_residual WitegSingleExceptions.filter 10453 53 .ordinary
    cut 32 cursor021 cursor022 segment021

end E1052Session3beb.Row695
