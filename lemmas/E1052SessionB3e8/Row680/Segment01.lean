import lemmas.E1052SessionB3e8.Row680.Cursors

/-!
Exact original E1052 H3 manifest row680, ordinary10337, position265.
Session: sess-20261214-0606-b3e8.
The original numerical search/certificate retains the credits in
PureNumericDefault.  Residual composition and cached adapter are by f2f3.
Original full-cursor generator: session7a76. Row680 adaptation: sessionb3e8.
Generated data is untrusted; each transition is proved by decide +kernel.
-/

namespace E1052SessionB3e8.Row680

open H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem segment01 :
    checkSegment WitegSingleExceptions.filter 10337 53 .ordinary
      9007199254740992 32 cursor01 cursor02 = true := by decide +kernel

end E1052SessionB3e8.Row680
