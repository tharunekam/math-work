import lemmas.E1052Session7a76.Row643.Segment00
import lemmas.E1052Session7a76.Row643.Segment01
import lemmas.E1052Session7a76.Row643.Segment02
import lemmas.E1052Session7a76.Row643.Segment03
import lemmas.E1052Session7a76.Row643.Segment04
import lemmas.E1052Session7a76.Row643.Segment05
import lemmas.E1052Session7a76.Row643.Segment06
import lemmas.E1052Session7a76.Row643.Segment07
import lemmas.E1052Session7a76.Row643.Segment08
import lemmas.E1052Session7a76.Row643.Segment09
import lemmas.E1052Session7a76.Row643.Segment10
import lemmas.E1052Session7a76.Row643.Segment11
import lemmas.E1052Session7a76.Row643.Segment12
import lemmas.E1052Session7a76.Row643.Segment13
import lemmas.E1052Session7a76.Row643.Segment14
import lemmas.E1052Session7a76.Row643.Segment15
import lemmas.E1052Session7a76.Row643.Segment16
import lemmas.E1052Session7a76.Row643.Segment17
import lemmas.E1052Session7a76.Row643.Segment18
import lemmas.E1052Session7a76.Row643.Segment19

/-!
Exact original E1052 H3 manifest row643, sixHoles3253, position6.
Session: sess-20261214-0603-7a76.
The original numerical search/certificate retains the credits in
PureNumericDefault.  Residual composition and cached adapter are by f2f3.
Literal segmentation and this row certificate are by session7a76.
Generated data is untrusted; each transition is proved by decide +kernel.
-/

namespace E1052Session7a76.Row643

open WitegForest WitegNumericInstructions WitegRejectedCover
open H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem residual_closed : rowResidual cursor00 = some 0 := by
  calc
    rowResidual cursor00 = rowResidual cursor01 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3253 53 .sixHoles
        1152921504606846976 32 cursor00 cursor01 segment00
    _ = rowResidual cursor02 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3253 53 .sixHoles
        1152921504606846976 32 cursor01 cursor02 segment01
    _ = rowResidual cursor03 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3253 53 .sixHoles
        1152921504606846976 32 cursor02 cursor03 segment02
    _ = rowResidual cursor04 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3253 53 .sixHoles
        1152921504606846976 32 cursor03 cursor04 segment03
    _ = rowResidual cursor05 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3253 53 .sixHoles
        1152921504606846976 32 cursor04 cursor05 segment04
    _ = rowResidual cursor06 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3253 53 .sixHoles
        1152921504606846976 32 cursor05 cursor06 segment05
    _ = rowResidual cursor07 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3253 53 .sixHoles
        1152921504606846976 32 cursor06 cursor07 segment06
    _ = rowResidual cursor08 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3253 53 .sixHoles
        1152921504606846976 32 cursor07 cursor08 segment07
    _ = rowResidual cursor09 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3253 53 .sixHoles
        1152921504606846976 32 cursor08 cursor09 segment08
    _ = rowResidual cursor10 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3253 53 .sixHoles
        1152921504606846976 32 cursor09 cursor10 segment09
    _ = rowResidual cursor11 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3253 53 .sixHoles
        1152921504606846976 32 cursor10 cursor11 segment10
    _ = rowResidual cursor12 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3253 53 .sixHoles
        1152921504606846976 32 cursor11 cursor12 segment11
    _ = rowResidual cursor13 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3253 53 .sixHoles
        1152921504606846976 32 cursor12 cursor13 segment12
    _ = rowResidual cursor14 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3253 53 .sixHoles
        1152921504606846976 32 cursor13 cursor14 segment13
    _ = rowResidual cursor15 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3253 53 .sixHoles
        1152921504606846976 32 cursor14 cursor15 segment14
    _ = rowResidual cursor16 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3253 53 .sixHoles
        1152921504606846976 32 cursor15 cursor16 segment15
    _ = rowResidual cursor17 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3253 53 .sixHoles
        1152921504606846976 32 cursor16 cursor17 segment16
    _ = rowResidual cursor18 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3253 53 .sixHoles
        1152921504606846976 32 cursor17 cursor18 segment17
    _ = rowResidual cursor19 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3253 53 .sixHoles
        1152921504606846976 32 cursor18 cursor19 segment18
    _ = rowResidual cursor20 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3253 53 .sixHoles
        1152921504606846976 32 cursor19 cursor20 segment19
    _ = some 0 := rfl

theorem position : sixHoleRows[6]? = some 3253 ∧
    sixHolesCells[6]? = some 0x780d83ab7df6fdf6fabefa8ed1b75ddbefbeb58c60ddf47adbd7da800e8eddb46c76eda3b7bea000c6d1d6ddc6dddf501db41d1d75efebda8ebaed5defbedf41bdf7dbe8ed76bed1daed7dbb776eebfed5baebdaeda0ebaf5effbfedff7bafef568dd5ddbdebbbddef7d5a37db6b5b3c := by decide +kernel

theorem accepted : test .sixHoles 3253 0x780d83ab7df6fdf6fabefa8ed1b75ddbefbeb58c60ddf47adbd7da800e8eddb46c76eda3b7bea000c6d1d6ddc6dddf501db41d1d75efebda8ebaed5defbedf41bdf7dbe8ed76bed1daed7dbb776eebfed5baebdaeda0ebaf5effbfedff7bafef568dd5ddbdebbbddef7d5a37db6b5b3c = true := by
  apply test_of_residual .sixHoles 3253 0x780d83ab7df6fdf6fabefa8ed1b75ddbefbeb58c60ddf47adbd7da800e8eddb46c76eda3b7bea000c6d1d6ddc6dddf501db41d1d75efebda8ebaed5defbedf41bdf7dbe8ed76bed1daed7dbb776eebfed5baebdaeda0ebaf5effbfedff7bafef568dd5ddbdebbbddef7d5a37db6b5b3c
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [cutoff_exact]
    have h := residual_closed
    rw [initial] at h
    exact h

theorem closed : (searchMode 3253 53 .sixHoles).unresolved = 0 :=
  single _ _ _ accepted

end E1052Session7a76.Row643
