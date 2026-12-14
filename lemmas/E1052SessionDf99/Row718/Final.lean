import lemmas.E1052SessionDf99.Row718.Segment00
import lemmas.E1052SessionDf99.Row718.Segment01
import lemmas.E1052SessionDf99.Row718.Segment02
import lemmas.E1052SessionDf99.Row718.Segment03
import lemmas.E1052SessionDf99.Row718.Segment04
import lemmas.E1052SessionDf99.Row718.Segment05
import lemmas.E1052SessionDf99.Row718.Segment06
import lemmas.E1052SessionDf99.Row718.Segment07
import lemmas.E1052SessionDf99.Row718.Segment08
import lemmas.E1052SessionDf99.Row718.Segment09
import lemmas.E1052SessionDf99.Row718.Segment10
import lemmas.E1052SessionDf99.Row718.Segment11
import lemmas.E1052SessionDf99.Row718.Segment12
import lemmas.E1052SessionDf99.Row718.Segment13
import lemmas.E1052SessionDf99.Row718.Segment14
import lemmas.E1052SessionDf99.Row718.Segment15
import lemmas.E1052SessionDf99.Row718.Segment16
import lemmas.E1052SessionDf99.Row718.Segment17
import lemmas.E1052SessionDf99.Row718.Segment18
import lemmas.E1052SessionDf99.Row718.Segment19
import lemmas.E1052SessionDf99.Row718.Segment20
import lemmas.E1052SessionDf99.Row718.Segment21
import lemmas.E1052SessionDf99.Row718.Segment22
import lemmas.E1052SessionDf99.Row718.Segment23
import lemmas.E1052SessionDf99.Row718.Segment24
import lemmas.E1052SessionDf99.Row718.Segment25
import lemmas.E1052SessionDf99.Row718.Segment26

/-!
Exact original E1052 H3 packet row718, ordinary19961, table position645.
Session: sess-20261214-0410-df99.
Original search/certificate credits remain in PureNumericDefault.
Exact residual composition and cached adapter are by f2f3.
Full-cursor segmentation pattern is from released row607 by session7a76.
Generated data is untrusted; each full transition is proved by decide +kernel.
Only the original position/test/search-closure triple is in scope.
-/

namespace E1052SessionDf99.Row718

open WitegForest WitegNumericInstructions WitegRejectedCover
open H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem residual_closed : rowResidual cursor00 = some 0 := by
  calc
    rowResidual cursor00 = rowResidual cursor01 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19961 53 .ordinary
        36028797018963968 32 cursor00 cursor01 segment00
    _ = rowResidual cursor02 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19961 53 .ordinary
        36028797018963968 32 cursor01 cursor02 segment01
    _ = rowResidual cursor03 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19961 53 .ordinary
        36028797018963968 32 cursor02 cursor03 segment02
    _ = rowResidual cursor04 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19961 53 .ordinary
        36028797018963968 32 cursor03 cursor04 segment03
    _ = rowResidual cursor05 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19961 53 .ordinary
        36028797018963968 32 cursor04 cursor05 segment04
    _ = rowResidual cursor06 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19961 53 .ordinary
        36028797018963968 32 cursor05 cursor06 segment05
    _ = rowResidual cursor07 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19961 53 .ordinary
        36028797018963968 32 cursor06 cursor07 segment06
    _ = rowResidual cursor08 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19961 53 .ordinary
        36028797018963968 32 cursor07 cursor08 segment07
    _ = rowResidual cursor09 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19961 53 .ordinary
        36028797018963968 32 cursor08 cursor09 segment08
    _ = rowResidual cursor10 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19961 53 .ordinary
        36028797018963968 32 cursor09 cursor10 segment09
    _ = rowResidual cursor11 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19961 53 .ordinary
        36028797018963968 32 cursor10 cursor11 segment10
    _ = rowResidual cursor12 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19961 53 .ordinary
        36028797018963968 32 cursor11 cursor12 segment11
    _ = rowResidual cursor13 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19961 53 .ordinary
        36028797018963968 32 cursor12 cursor13 segment12
    _ = rowResidual cursor14 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19961 53 .ordinary
        36028797018963968 32 cursor13 cursor14 segment13
    _ = rowResidual cursor15 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19961 53 .ordinary
        36028797018963968 32 cursor14 cursor15 segment14
    _ = rowResidual cursor16 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19961 53 .ordinary
        36028797018963968 32 cursor15 cursor16 segment15
    _ = rowResidual cursor17 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19961 53 .ordinary
        36028797018963968 32 cursor16 cursor17 segment16
    _ = rowResidual cursor18 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19961 53 .ordinary
        36028797018963968 32 cursor17 cursor18 segment17
    _ = rowResidual cursor19 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19961 53 .ordinary
        36028797018963968 32 cursor18 cursor19 segment18
    _ = rowResidual cursor20 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19961 53 .ordinary
        36028797018963968 32 cursor19 cursor20 segment19
    _ = rowResidual cursor21 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19961 53 .ordinary
        36028797018963968 32 cursor20 cursor21 segment20
    _ = rowResidual cursor22 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19961 53 .ordinary
        36028797018963968 32 cursor21 cursor22 segment21
    _ = rowResidual cursor23 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19961 53 .ordinary
        36028797018963968 32 cursor22 cursor23 segment22
    _ = rowResidual cursor24 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19961 53 .ordinary
        36028797018963968 32 cursor23 cursor24 segment23
    _ = rowResidual cursor25 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19961 53 .ordinary
        36028797018963968 32 cursor24 cursor25 segment24
    _ = rowResidual cursor26 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19961 53 .ordinary
        36028797018963968 32 cursor25 cursor26 segment25
    _ = rowResidual cursor27 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19961 53 .ordinary
        36028797018963968 32 cursor26 cursor27 segment26
    _ = some 0 := rfl

end E1052SessionDf99.Row718

namespace E1052H3Ced9.Remaining.Ordinary19961

open WitegForest WitegNumericInstructions WitegRejectedCover
open H3ResidualF2f3 E1052SessionDf99.Row718

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem position : ordinaryRows[645]? = some 19961 ∧
    ordinaryCells[645]? = some 0x4eaed6003add7583aeb6f51f55df576aefabebeba0fd5fbebf5efd5eae00c0007d575d7b68c000777f57dabb76d7daf5b6beff5beb60276800e37fd5d53b404f5bfeaea9fb5b680eeadbbaeac7d1b6b5f7dfeb7dfeff7faffffabeff5b7afed401daed6bed1d7db5baebd07a3e8faeffaeadd6ed1ff6eebead1b7b7bd7778f7fffab6debbef7f6ddedf7bead180eafb6ed6daeadd37 := by decide +kernel

theorem accepted : test .ordinary 19961 0x4eaed6003add7583aeb6f51f55df576aefabebeba0fd5fbebf5efd5eae00c0007d575d7b68c000777f57dabb76d7daf5b6beff5beb60276800e37fd5d53b404f5bfeaea9fb5b680eeadbbaeac7d1b6b5f7dfeb7dfeff7faffffabeff5b7afed401daed6bed1d7db5baebd07a3e8faeffaeadd6ed1ff6eebead1b7b7bd7778f7fffab6debbef7f6ddedf7bead180eafb6ed6daeadd37 = true := by
  apply test_of_residual .ordinary 19961 0x4eaed6003add7583aeb6f51f55df576aefabebeba0fd5fbebf5efd5eae00c0007d575d7b68c000777f57dabb76d7daf5b6beff5beb60276800e37fd5d53b404f5bfeaea9fb5b680eeadbbaeac7d1b6b5f7dfeb7dfeff7faffffabeff5b7afed401daed6bed1d7db5baebd07a3e8faeffaeadd6ed1ff6eebead1b7b7bd7778f7fffab6debbef7f6ddedf7bead180eafb6ed6daeadd37
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [cutoff_exact]
    have h := residual_closed
    rw [initial] at h
    exact h

theorem closed : (searchMode 19961 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary19961
