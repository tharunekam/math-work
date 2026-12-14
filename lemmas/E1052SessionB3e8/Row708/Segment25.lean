import lemmas.E1052SessionB3e8.Row708.Cursors

/-!
Exact original E1052 H3 manifest row708, ordinary15661, position479.
Session: sess-20261214-0606-b3e8.
The original numerical search/certificate retains the credits in
PureNumericDefault.  Residual composition and cached adapter are by f2f3.
Original full-cursor generator: session7a76. Row708 adaptation: sessionb3e8.
Generated data is untrusted; each transition is proved by decide +kernel.
-/

namespace E1052SessionB3e8.Row708

open H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem segment25 :
    checkSegment WitegSingleExceptions.filter 15661 53 .ordinary
      562949953421312 32 cursor25 cursor26 = true := by decide +kernel

end E1052SessionB3e8.Row708
