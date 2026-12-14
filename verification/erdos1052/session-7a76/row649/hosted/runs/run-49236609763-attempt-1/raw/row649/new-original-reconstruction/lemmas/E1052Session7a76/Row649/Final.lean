import lemmas.E1052Session7a76.Row649.Segment00
import lemmas.E1052Session7a76.Row649.Segment01
import lemmas.E1052Session7a76.Row649.Segment02
import lemmas.E1052Session7a76.Row649.Segment03
import lemmas.E1052Session7a76.Row649.Segment04
import lemmas.E1052Session7a76.Row649.Segment05
import lemmas.E1052Session7a76.Row649.Segment06
import lemmas.E1052Session7a76.Row649.Segment07
import lemmas.E1052Session7a76.Row649.Segment08
import lemmas.E1052Session7a76.Row649.Segment09
import lemmas.E1052Session7a76.Row649.Segment10
import lemmas.E1052Session7a76.Row649.Segment11
import lemmas.E1052Session7a76.Row649.Segment12
import lemmas.E1052Session7a76.Row649.Segment13
import lemmas.E1052Session7a76.Row649.Segment14
import lemmas.E1052Session7a76.Row649.Segment15
import lemmas.E1052Session7a76.Row649.Segment16
import lemmas.E1052Session7a76.Row649.Segment17
import lemmas.E1052Session7a76.Row649.Segment18
import lemmas.E1052Session7a76.Row649.Segment19

/-!
Exact original E1052 H3 manifest row649, ordinary21997, position734.
Session: sess-20261214-0603-7a76.
The original numerical search/certificate retains the credits in
PureNumericDefault.  Residual composition and cached adapter are by f2f3.
Literal segmentation and this row certificate are by session7a76.
Generated data is untrusted; each transition is proved by decide +kernel.
-/

namespace E1052Session7a76.Row649

open WitegForest WitegNumericInstructions WitegRejectedCover
open H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem residual_closed : rowResidual cursor00 = some 0 := by
  calc
    rowResidual cursor00 = rowResidual cursor01 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21997 53 .ordinary
        36028797018963968 32 cursor00 cursor01 segment00
    _ = rowResidual cursor02 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21997 53 .ordinary
        36028797018963968 32 cursor01 cursor02 segment01
    _ = rowResidual cursor03 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21997 53 .ordinary
        36028797018963968 32 cursor02 cursor03 segment02
    _ = rowResidual cursor04 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21997 53 .ordinary
        36028797018963968 32 cursor03 cursor04 segment03
    _ = rowResidual cursor05 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21997 53 .ordinary
        36028797018963968 32 cursor04 cursor05 segment04
    _ = rowResidual cursor06 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21997 53 .ordinary
        36028797018963968 32 cursor05 cursor06 segment05
    _ = rowResidual cursor07 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21997 53 .ordinary
        36028797018963968 32 cursor06 cursor07 segment06
    _ = rowResidual cursor08 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21997 53 .ordinary
        36028797018963968 32 cursor07 cursor08 segment07
    _ = rowResidual cursor09 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21997 53 .ordinary
        36028797018963968 32 cursor08 cursor09 segment08
    _ = rowResidual cursor10 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21997 53 .ordinary
        36028797018963968 32 cursor09 cursor10 segment09
    _ = rowResidual cursor11 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21997 53 .ordinary
        36028797018963968 32 cursor10 cursor11 segment10
    _ = rowResidual cursor12 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21997 53 .ordinary
        36028797018963968 32 cursor11 cursor12 segment11
    _ = rowResidual cursor13 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21997 53 .ordinary
        36028797018963968 32 cursor12 cursor13 segment12
    _ = rowResidual cursor14 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21997 53 .ordinary
        36028797018963968 32 cursor13 cursor14 segment13
    _ = rowResidual cursor15 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21997 53 .ordinary
        36028797018963968 32 cursor14 cursor15 segment14
    _ = rowResidual cursor16 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21997 53 .ordinary
        36028797018963968 32 cursor15 cursor16 segment15
    _ = rowResidual cursor17 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21997 53 .ordinary
        36028797018963968 32 cursor16 cursor17 segment16
    _ = rowResidual cursor18 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21997 53 .ordinary
        36028797018963968 32 cursor17 cursor18 segment17
    _ = rowResidual cursor19 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21997 53 .ordinary
        36028797018963968 32 cursor18 cursor19 segment18
    _ = rowResidual cursor20 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21997 53 .ordinary
        36028797018963968 32 cursor19 cursor20 segment19
    _ = some 0 := rfl

theorem position : ordinaryRows[734]? = some 21997 ∧
    ordinaryCells[734]? = some 0x3ded7dac0000077fab475b75d68f5bdb7dbf56eed0746eaeb7df68fbeaed6ea009baed75db5da00ffffb576bed757ded6dd1d6ebabfed5bac7b4001f68375f6b63db7bdfdefbaffaac068fab75dfebbfdff6baed751b7deb5eedff6bf5bef5b7bd7bddbfedf63df77bead1daf6bfedbab5b37 := by decide +kernel

theorem accepted : test .ordinary 21997 0x3ded7dac0000077fab475b75d68f5bdb7dbf56eed0746eaeb7df68fbeaed6ea009baed75db5da00ffffb576bed757ded6dd1d6ebabfed5bac7b4001f68375f6b63db7bdfdefbaffaac068fab75dfebbfdff6baed751b7deb5eedff6bf5bef5b7bd7bddbfedf63df77bead1daf6bfedbab5b37 = true := by
  apply test_of_residual .ordinary 21997 0x3ded7dac0000077fab475b75d68f5bdb7dbf56eed0746eaeb7df68fbeaed6ea009baed75db5da00ffffb576bed757ded6dd1d6ebabfed5bac7b4001f68375f6b63db7bdfdefbaffaac068fab75dfebbfdff6baed751b7deb5eedff6bf5bef5b7bd7bddbfedf63df77bead1daf6bfedbab5b37
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [cutoff_exact]
    have h := residual_closed
    rw [initial] at h
    exact h

theorem closed : (searchMode 21997 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052Session7a76.Row649
