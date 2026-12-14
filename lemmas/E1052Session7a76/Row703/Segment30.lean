import lemmas.E1052Session7a76.Row703.Cursors

/-!
Exact original H3 row703: ordinary, base18013, original position564.
Session: sess-20261214-0603-7a76.
Original search and certificates retain the credits in PureNumericDefault.
Exact residual composition and adapter: f2f3. Literal segmentation: session7a76.
Full cursor data is untrusted; every transition is proved by decide +kernel.
Implicit zero actions remain part of the original decoder semantics.
-/

namespace E1052Session7a76.Row703

open H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem segment30 :
    checkSegment WitegSingleExceptions.filter 18013 53 .ordinary
      9007199254740992 16 cursor30 cursor31 = true := by decide +kernel

end E1052Session7a76.Row703
