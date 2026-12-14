import lemmas.E1052Session1754.Row693.Segment00
import lemmas.E1052Session1754.Row693.Segment01
import lemmas.E1052Session1754.Row693.Segment02
import lemmas.E1052Session1754.Row693.Segment03
import lemmas.E1052Session1754.Row693.Segment04
import lemmas.E1052Session1754.Row693.Segment05
import lemmas.E1052Session1754.Row693.Segment06
import lemmas.E1052Session1754.Row693.Segment07
import lemmas.E1052Session1754.Row693.Segment08
import lemmas.E1052Session1754.Row693.Segment09
import lemmas.E1052Session1754.Row693.Segment10
import lemmas.E1052Session1754.Row693.Segment11
import lemmas.E1052Session1754.Row693.Segment12
import lemmas.E1052Session1754.Row693.Segment13
import lemmas.E1052Session1754.Row693.Segment14
import lemmas.E1052Session1754.Row693.Segment15
import lemmas.E1052Session1754.Row693.Segment16
import lemmas.E1052Session1754.Row693.Segment17
import lemmas.E1052Session1754.Row693.Segment18
import lemmas.E1052Session1754.Row693.Segment19
import lemmas.E1052Session1754.Row693.Segment20
import lemmas.E1052Session1754.Row693.Segment21
import lemmas.E1052Session1754.Row693.Segment22
import lemmas.E1052Session1754.Row693.Segment23

/-!
Exact original E1052 H3 manifest row693, ordinary3209, position16.
Session: sess-20261214-0557-1754.
The original numerical search/certificate retains the credits in
PureNumericDefault.  Residual composition and cached adapter are by f2f3.
Literal segmentation method is by session7a76; exact-row adaptation is by session1754.
Generated data is untrusted; each transition is proved by decide +kernel.
-/

namespace E1052Session1754.Row693

open WitegForest WitegNumericInstructions WitegRejectedCover
open H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem residual_closed : rowResidual cursor00 = some 0 := by
  calc
    rowResidual cursor00 = rowResidual cursor01 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3209 53 .ordinary
        2251799813685248 32 cursor00 cursor01 segment00
    _ = rowResidual cursor02 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3209 53 .ordinary
        2251799813685248 32 cursor01 cursor02 segment01
    _ = rowResidual cursor03 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3209 53 .ordinary
        2251799813685248 32 cursor02 cursor03 segment02
    _ = rowResidual cursor04 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3209 53 .ordinary
        2251799813685248 32 cursor03 cursor04 segment03
    _ = rowResidual cursor05 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3209 53 .ordinary
        2251799813685248 32 cursor04 cursor05 segment04
    _ = rowResidual cursor06 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3209 53 .ordinary
        2251799813685248 32 cursor05 cursor06 segment05
    _ = rowResidual cursor07 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3209 53 .ordinary
        2251799813685248 32 cursor06 cursor07 segment06
    _ = rowResidual cursor08 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3209 53 .ordinary
        2251799813685248 32 cursor07 cursor08 segment07
    _ = rowResidual cursor09 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3209 53 .ordinary
        2251799813685248 32 cursor08 cursor09 segment08
    _ = rowResidual cursor10 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3209 53 .ordinary
        2251799813685248 32 cursor09 cursor10 segment09
    _ = rowResidual cursor11 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3209 53 .ordinary
        2251799813685248 32 cursor10 cursor11 segment10
    _ = rowResidual cursor12 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3209 53 .ordinary
        2251799813685248 32 cursor11 cursor12 segment11
    _ = rowResidual cursor13 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3209 53 .ordinary
        2251799813685248 32 cursor12 cursor13 segment12
    _ = rowResidual cursor14 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3209 53 .ordinary
        2251799813685248 32 cursor13 cursor14 segment13
    _ = rowResidual cursor15 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3209 53 .ordinary
        2251799813685248 32 cursor14 cursor15 segment14
    _ = rowResidual cursor16 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3209 53 .ordinary
        2251799813685248 32 cursor15 cursor16 segment15
    _ = rowResidual cursor17 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3209 53 .ordinary
        2251799813685248 32 cursor16 cursor17 segment16
    _ = rowResidual cursor18 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3209 53 .ordinary
        2251799813685248 32 cursor17 cursor18 segment17
    _ = rowResidual cursor19 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3209 53 .ordinary
        2251799813685248 32 cursor18 cursor19 segment18
    _ = rowResidual cursor20 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3209 53 .ordinary
        2251799813685248 32 cursor19 cursor20 segment19
    _ = rowResidual cursor21 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3209 53 .ordinary
        2251799813685248 32 cursor20 cursor21 segment20
    _ = rowResidual cursor22 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3209 53 .ordinary
        2251799813685248 32 cursor21 cursor22 segment21
    _ = rowResidual cursor23 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3209 53 .ordinary
        2251799813685248 32 cursor22 cursor23 segment22
    _ = rowResidual cursor24 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3209 53 .ordinary
        2251799813685248 32 cursor23 cursor24 segment23
    _ = some 0 := rfl

theorem position : ordinaryRows[16]? = some 3209 ∧
    ordinaryCells[16]? = some 0xdc1f7ab83afbd5defeda003efabadf506b1bebeb5ff6afa8000000000fa8ff5e3edd5ddda3dbeddedddedddff47ab7adbda3fd7ffbfeffffb4004fabbafad0074063da37d5ea7675bdff57dbfffeffffdbbea83d13a37b47adf7df5747afbeafbd5f5beafaebeaed01ff7fdbd5d6fa8fbdf5f6bb77d6babbb7bd777bbdefaba89bedb5f56ed33 := by decide +kernel

theorem accepted : test .ordinary 3209 0xdc1f7ab83afbd5defeda003efabadf506b1bebeb5ff6afa8000000000fa8ff5e3edd5ddda3dbeddedddedddff47ab7adbda3fd7ffbfeffffb4004fabbafad0074063da37d5ea7675bdff57dbfffeffffdbbea83d13a37b47adf7df5747afbeafbd5f5beafaebeaed01ff7fdbd5d6fa8fbdf5f6bb77d6babbb7bd777bbdefaba89bedb5f56ed33 = true := by
  apply test_of_residual .ordinary 3209 0xdc1f7ab83afbd5defeda003efabadf506b1bebeb5ff6afa8000000000fa8ff5e3edd5ddda3dbeddedddedddff47ab7adbda3fd7ffbfeffffb4004fabbafad0074063da37d5ea7675bdff57dbfffeffffdbbea83d13a37b47adf7df5747afbeafbd5f5beafaebeaed01ff7fdbd5d6fa8fbdf5f6bb77d6babbb7bd777bbdefaba89bedb5f56ed33
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [cutoff_exact]
    have h := residual_closed
    rw [initial] at h
    exact h

theorem closed : (searchMode 3209 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052Session1754.Row693
