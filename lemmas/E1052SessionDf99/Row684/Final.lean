import lemmas.E1052SessionDf99.Row684.Segment00
import lemmas.E1052SessionDf99.Row684.Segment01
import lemmas.E1052SessionDf99.Row684.Segment02
import lemmas.E1052SessionDf99.Row684.Segment03
import lemmas.E1052SessionDf99.Row684.Segment04
import lemmas.E1052SessionDf99.Row684.Segment05
import lemmas.E1052SessionDf99.Row684.Segment06
import lemmas.E1052SessionDf99.Row684.Segment07
import lemmas.E1052SessionDf99.Row684.Segment08
import lemmas.E1052SessionDf99.Row684.Segment09
import lemmas.E1052SessionDf99.Row684.Segment10
import lemmas.E1052SessionDf99.Row684.Segment11
import lemmas.E1052SessionDf99.Row684.Segment12
import lemmas.E1052SessionDf99.Row684.Segment13
import lemmas.E1052SessionDf99.Row684.Segment14
import lemmas.E1052SessionDf99.Row684.Segment15
import lemmas.E1052SessionDf99.Row684.Segment16
import lemmas.E1052SessionDf99.Row684.Segment17
import lemmas.E1052SessionDf99.Row684.Segment18
import lemmas.E1052SessionDf99.Row684.Segment19
import lemmas.E1052SessionDf99.Row684.Segment20
import lemmas.E1052SessionDf99.Row684.Segment21
import lemmas.E1052SessionDf99.Row684.Segment22

/-!
Exact original E1052 H3 packet row684, ordinary4273, table position49.
Session: sess-20261214-0410-df99.
Original search/certificate credits remain in PureNumericDefault.
Exact residual composition and cached adapter are by f2f3.
Full-cursor segmentation pattern is from released row607 by session7a76.
Generated data is untrusted; each full transition is proved by decide +kernel.
Only the original position/test/search-closure triple is in scope.
-/

namespace E1052SessionDf99.Row684

open WitegForest WitegNumericInstructions WitegRejectedCover
open H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem residual_closed : rowResidual cursor00 = some 0 := by
  calc
    rowResidual cursor00 = rowResidual cursor01 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 4273 53 .ordinary
        562949953421312 32 cursor00 cursor01 segment00
    _ = rowResidual cursor02 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 4273 53 .ordinary
        562949953421312 32 cursor01 cursor02 segment01
    _ = rowResidual cursor03 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 4273 53 .ordinary
        562949953421312 32 cursor02 cursor03 segment02
    _ = rowResidual cursor04 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 4273 53 .ordinary
        562949953421312 32 cursor03 cursor04 segment03
    _ = rowResidual cursor05 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 4273 53 .ordinary
        562949953421312 32 cursor04 cursor05 segment04
    _ = rowResidual cursor06 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 4273 53 .ordinary
        562949953421312 32 cursor05 cursor06 segment05
    _ = rowResidual cursor07 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 4273 53 .ordinary
        562949953421312 32 cursor06 cursor07 segment06
    _ = rowResidual cursor08 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 4273 53 .ordinary
        562949953421312 32 cursor07 cursor08 segment07
    _ = rowResidual cursor09 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 4273 53 .ordinary
        562949953421312 32 cursor08 cursor09 segment08
    _ = rowResidual cursor10 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 4273 53 .ordinary
        562949953421312 32 cursor09 cursor10 segment09
    _ = rowResidual cursor11 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 4273 53 .ordinary
        562949953421312 32 cursor10 cursor11 segment10
    _ = rowResidual cursor12 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 4273 53 .ordinary
        562949953421312 32 cursor11 cursor12 segment11
    _ = rowResidual cursor13 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 4273 53 .ordinary
        562949953421312 32 cursor12 cursor13 segment12
    _ = rowResidual cursor14 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 4273 53 .ordinary
        562949953421312 32 cursor13 cursor14 segment13
    _ = rowResidual cursor15 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 4273 53 .ordinary
        562949953421312 32 cursor14 cursor15 segment14
    _ = rowResidual cursor16 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 4273 53 .ordinary
        562949953421312 32 cursor15 cursor16 segment15
    _ = rowResidual cursor17 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 4273 53 .ordinary
        562949953421312 32 cursor16 cursor17 segment16
    _ = rowResidual cursor18 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 4273 53 .ordinary
        562949953421312 32 cursor17 cursor18 segment17
    _ = rowResidual cursor19 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 4273 53 .ordinary
        562949953421312 32 cursor18 cursor19 segment18
    _ = rowResidual cursor20 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 4273 53 .ordinary
        562949953421312 32 cursor19 cursor20 segment19
    _ = rowResidual cursor21 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 4273 53 .ordinary
        562949953421312 32 cursor20 cursor21 segment20
    _ = rowResidual cursor22 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 4273 53 .ordinary
        562949953421312 32 cursor21 cursor22 segment21
    _ = rowResidual cursor23 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 4273 53 .ordinary
        562949953421312 32 cursor22 cursor23 segment22
    _ = some 0 := rfl

end E1052SessionDf99.Row684

namespace E1052H3Ced9.Remaining.Ordinary4273

open WitegForest WitegNumericInstructions WitegRejectedCover
open H3ResidualF2f3 E1052SessionDf99.Row684

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem position : ordinaryRows[49]? = some 4273 ∧
    ordinaryCells[49]? = some 0x7bdafb58003fd7d47f7f576b750757fdb575d6bffed5d5d63adda003a8000300068d83a8ddb76dcddb76dfa8ed75ebd7fd5d1d077b6aed76be837d5d75fb7edfc37aebf6fdbffd7fffffffd5ef5d7df546c40dbed5add6bddbfed1daf41df7dd5b5fad7d5ac75eb76bdebdeef6ebfedf63df77beafb5007b5dbfdf5babeaeaed31 := by decide +kernel

theorem accepted : test .ordinary 4273 0x7bdafb58003fd7d47f7f576b750757fdb575d6bffed5d5d63adda003a8000300068d83a8ddb76dcddb76dfa8ed75ebd7fd5d1d077b6aed76be837d5d75fb7edfc37aebf6fdbffd7fffffffd5ef5d7df546c40dbed5add6bddbfed1daf41df7dd5b5fad7d5ac75eb76bdebdeef6ebfedf63df77beafb5007b5dbfdf5babeaeaed31 = true := by
  apply test_of_residual .ordinary 4273 0x7bdafb58003fd7d47f7f576b750757fdb575d6bffed5d5d63adda003a8000300068d83a8ddb76dcddb76dfa8ed75ebd7fd5d1d077b6aed76be837d5d75fb7edfc37aebf6fdbffd7fffffffd5ef5d7df546c40dbed5add6bddbfed1daf41df7dd5b5fad7d5ac75eb76bdebdeef6ebfedf63df77beafb5007b5dbfdf5babeaeaed31
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [cutoff_exact]
    have h := residual_closed
    rw [initial] at h
    exact h

theorem closed : (searchMode 4273 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary4273
