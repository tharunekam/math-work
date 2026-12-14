import lemmas.E1052Session3beb.Row697.Data

/-! Exact original row697.
Original search/certificates: Witeg/d425/324f/ced9 and inherited contributors.
Residual composition/adapter: sess-20261211-2242-f2f3.
Literal segmentation: sess-20261214-0600-3beb.
-/

namespace E1052Session3beb.Row697
open WitegForest H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem segment016 :
    checkSegment WitegSingleExceptions.filter 12689 53 .ordinary
      cut 32 cursor016 cursor017 = true := by
  decide +kernel

theorem residual016 : denote cursor016 = denote cursor017 :=
  checkSegment_preserves_residual WitegSingleExceptions.filter 12689 53 .ordinary
    cut 32 cursor016 cursor017 segment016

end E1052Session3beb.Row697
