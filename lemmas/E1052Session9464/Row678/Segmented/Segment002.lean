import E1052Session9464.Row678.Segmented.Cursors

/-!
Exact original H3 row678: sixHoles3593, original table position8.
Session: sess-20261214-0558-9464.
Original verifier and certificates retain their inherited authorship.
Residual composition and cached adapter: f2f3.
Full-cursor generator/emitter template: session7a76's accepted row607.
Witness data is untrusted; every transition requires decide +kernel.
-/

namespace E1052Session9464.Row678.Segmented

open H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem segment002 :
    checkSegment WitegSingleExceptions.filter 3593 53 .sixHoles
      144115188075855872 32 cursor002 cursor003 = true := by decide +kernel

end E1052Session9464.Row678.Segmented
