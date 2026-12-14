import lemmas.E1052SessionDf99.Row718.Cursors

/-!
Exact original E1052 H3 packet row718, ordinary19961, table position645.
Session: sess-20261214-0410-df99.
Original search/certificate credits remain in PureNumericDefault.
Exact residual composition and cached adapter are by f2f3.
Full-cursor segmentation pattern is from released row607 by session7a76.
Generated data is untrusted; each full transition is proved by decide +kernel.
Only the original position/test/search-closure triple is in scope.
-/

namespace E1052SessionDf99.Row718

open H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem segment05 :
    checkSegment WitegSingleExceptions.filter 19961 53 .ordinary
      36028797018963968 32 cursor05 cursor06 = true := by decide +kernel

end E1052SessionDf99.Row718
