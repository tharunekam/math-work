import lemmas.E1052Session026b.Row765.Cursors

/-!
Exact original E1052 H3 manifest row765, ordinary5749, position96.
Session: sess-20261214-0607-026b.
The original numerical search/certificate retains the credits in
PureNumericDefault.  Residual composition and cached adapter are by f2f3.
Full-cursor segmentation method is by session7a76; exact row765 by session026b.
Generated data is untrusted; each transition is proved by decide +kernel.
-/

namespace E1052Session026b.Row765

open H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem segment01 :
    checkSegment WitegSingleExceptions.filter 5749 53 .ordinary
      4398046511104 32 cursor01 cursor02 = true := by decide +kernel

end E1052Session026b.Row765
