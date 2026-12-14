import lemmas.E1052Session7a76.Row649.Segment09A
import lemmas.E1052Session7a76.Row649.Segment09B

/-!
Exact original row649 transition09 split after the recorded native failure.
Session sess-20261214-0603-7a76. New hosted reconstruction.
All original search, certificate and residual-interface credits are retained.
The full midpoint is untrusted data; both transitions use decide +kernel.
-/

namespace E1052Session7a76.Row649

open H3SegmentedF2f3

theorem segment09 : rowResidual cursor09 = rowResidual cursor10 := by
  calc
    rowResidual cursor09 = rowResidual cursor09mid :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21997 53 .ordinary
        36028797018963968 16 cursor09 cursor09mid segment09a
    _ = rowResidual cursor10 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21997 53 .ordinary
        36028797018963968 16 cursor09mid cursor10 segment09b

end E1052Session7a76.Row649
