import lemmas.E1052Session7a76.Row649.Midpoint09

/-!
Exact original row649 transition09 split after the recorded native failure.
Session sess-20261214-0603-7a76. New hosted reconstruction.
All original search, certificate and residual-interface credits are retained.
The full midpoint is untrusted data; both transitions use decide +kernel.
-/

namespace E1052Session7a76.Row649

open H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem segment09b :
    checkSegment WitegSingleExceptions.filter 21997 53 .ordinary
      36028797018963968 16 cursor09mid cursor10 = true := by decide +kernel

end E1052Session7a76.Row649
