import lemmas.E1052Session026b.Row759.Segment00
import lemmas.E1052Session026b.Row759.Segment01
import lemmas.E1052Session026b.Row759.Segment02
import lemmas.E1052Session026b.Row759.Segment03
import lemmas.E1052Session026b.Row759.Segment04
import lemmas.E1052Session026b.Row759.Segment05
import lemmas.E1052Session026b.Row759.Segment06
import lemmas.E1052Session026b.Row759.Segment07
import lemmas.E1052Session026b.Row759.Segment08
import lemmas.E1052Session026b.Row759.Segment09
import lemmas.E1052Session026b.Row759.Segment10
import lemmas.E1052Session026b.Row759.Segment11
import lemmas.E1052Session026b.Row759.Segment12
import lemmas.E1052Session026b.Row759.Segment13
import lemmas.E1052Session026b.Row759.Segment14
import lemmas.E1052Session026b.Row759.Segment15
import lemmas.E1052Session026b.Row759.Segment16
import lemmas.E1052Session026b.Row759.Segment17
import lemmas.E1052Session026b.Row759.Segment18
import lemmas.E1052Session026b.Row759.Segment19
import lemmas.E1052Session026b.Row759.Segment20
import lemmas.E1052Session026b.Row759.Segment21
import lemmas.E1052Session026b.Row759.Segment22
import lemmas.E1052Session026b.Row759.Segment23
import lemmas.E1052Session026b.Row759.Segment24
import lemmas.E1052Session026b.Row759.Segment25
import lemmas.E1052Session026b.Row759.Segment26
import lemmas.E1052Session026b.Row759.Segment27
import lemmas.E1052Session026b.Row759.Segment28
import lemmas.E1052Session026b.Row759.Segment29
import lemmas.E1052Session026b.Row759.Segment30
import lemmas.E1052Session026b.Row759.Segment31
import lemmas.E1052Session026b.Row759.Segment32
import lemmas.E1052Session026b.Row759.Segment33

/-!
Exact original E1052 H3 manifest row759, ordinary8521, position197.
Session: sess-20261214-0607-026b.
The original numerical search/certificate retains the credits in
PureNumericDefault.  Residual composition and cached adapter are by f2f3.
Full-cursor segmentation method is by session7a76; exact row759 by session026b.
Generated data is untrusted; each transition is proved by decide +kernel.
-/

namespace E1052Session026b.Row759

open WitegForest WitegNumericInstructions WitegRejectedCover
open H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem residual_closed : rowResidual cursor00 = some 0 := by
  calc
    rowResidual cursor00 = rowResidual cursor01 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 8521 53 .ordinary
        9007199254740992 32 cursor00 cursor01 segment00
    _ = rowResidual cursor02 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 8521 53 .ordinary
        9007199254740992 32 cursor01 cursor02 segment01
    _ = rowResidual cursor03 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 8521 53 .ordinary
        9007199254740992 32 cursor02 cursor03 segment02
    _ = rowResidual cursor04 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 8521 53 .ordinary
        9007199254740992 32 cursor03 cursor04 segment03
    _ = rowResidual cursor05 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 8521 53 .ordinary
        9007199254740992 32 cursor04 cursor05 segment04
    _ = rowResidual cursor06 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 8521 53 .ordinary
        9007199254740992 32 cursor05 cursor06 segment05
    _ = rowResidual cursor07 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 8521 53 .ordinary
        9007199254740992 32 cursor06 cursor07 segment06
    _ = rowResidual cursor08 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 8521 53 .ordinary
        9007199254740992 32 cursor07 cursor08 segment07
    _ = rowResidual cursor09 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 8521 53 .ordinary
        9007199254740992 32 cursor08 cursor09 segment08
    _ = rowResidual cursor10 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 8521 53 .ordinary
        9007199254740992 32 cursor09 cursor10 segment09
    _ = rowResidual cursor11 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 8521 53 .ordinary
        9007199254740992 32 cursor10 cursor11 segment10
    _ = rowResidual cursor12 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 8521 53 .ordinary
        9007199254740992 32 cursor11 cursor12 segment11
    _ = rowResidual cursor13 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 8521 53 .ordinary
        9007199254740992 32 cursor12 cursor13 segment12
    _ = rowResidual cursor14 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 8521 53 .ordinary
        9007199254740992 32 cursor13 cursor14 segment13
    _ = rowResidual cursor15 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 8521 53 .ordinary
        9007199254740992 32 cursor14 cursor15 segment14
    _ = rowResidual cursor16 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 8521 53 .ordinary
        9007199254740992 32 cursor15 cursor16 segment15
    _ = rowResidual cursor17 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 8521 53 .ordinary
        9007199254740992 32 cursor16 cursor17 segment16
    _ = rowResidual cursor18 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 8521 53 .ordinary
        9007199254740992 32 cursor17 cursor18 segment17
    _ = rowResidual cursor19 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 8521 53 .ordinary
        9007199254740992 32 cursor18 cursor19 segment18
    _ = rowResidual cursor20 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 8521 53 .ordinary
        9007199254740992 32 cursor19 cursor20 segment19
    _ = rowResidual cursor21 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 8521 53 .ordinary
        9007199254740992 32 cursor20 cursor21 segment20
    _ = rowResidual cursor22 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 8521 53 .ordinary
        9007199254740992 32 cursor21 cursor22 segment21
    _ = rowResidual cursor23 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 8521 53 .ordinary
        9007199254740992 32 cursor22 cursor23 segment22
    _ = rowResidual cursor24 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 8521 53 .ordinary
        9007199254740992 32 cursor23 cursor24 segment23
    _ = rowResidual cursor25 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 8521 53 .ordinary
        9007199254740992 32 cursor24 cursor25 segment24
    _ = rowResidual cursor26 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 8521 53 .ordinary
        9007199254740992 32 cursor25 cursor26 segment25
    _ = rowResidual cursor27 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 8521 53 .ordinary
        9007199254740992 32 cursor26 cursor27 segment26
    _ = rowResidual cursor28 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 8521 53 .ordinary
        9007199254740992 32 cursor27 cursor28 segment27
    _ = rowResidual cursor29 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 8521 53 .ordinary
        9007199254740992 32 cursor28 cursor29 segment28
    _ = rowResidual cursor30 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 8521 53 .ordinary
        9007199254740992 32 cursor29 cursor30 segment29
    _ = rowResidual cursor31 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 8521 53 .ordinary
        9007199254740992 32 cursor30 cursor31 segment30
    _ = rowResidual cursor32 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 8521 53 .ordinary
        9007199254740992 32 cursor31 cursor32 segment31
    _ = rowResidual cursor33 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 8521 53 .ordinary
        9007199254740992 32 cursor32 cursor33 segment32
    _ = rowResidual cursor34 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 8521 53 .ordinary
        9007199254740992 32 cursor33 cursor34 segment33
    _ = some 0 := rfl

theorem position : ordinaryRows[197]? = some 8521 ∧
    ordinaryCells[197]? = some 0x76b83da03efb8031e803a3bb5d41bb7ddfbdabaebbbeaeae800c6fed5d5dea03f7ea3daeba3bbd5d1d758faefa00dbeefadbeeefbfab8ddb7751eafadd07d5e8efbd5b6d77ad6ebed7a83eda03fd41fea0dddaf7d776ad183daea31ffd6d7ff55f07803d580f56ddffaf6bedaffeffeabbeafbdbdbaf7ddbdbeaf7af5bed07abad6d37f55d5d5ddbaeb7aeef5001a37df6bafab6d1ded6b5b6bfeffdab63efbbfeb5f6fad6d76da3ada376aeedddbd777bbdefab41f7af6beda3b5f6dad7d5f6d35 := by decide +kernel

theorem accepted : test .ordinary 8521 0x76b83da03efb8031e803a3bb5d41bb7ddfbdabaebbbeaeae800c6fed5d5dea03f7ea3daeba3bbd5d1d758faefa00dbeefadbeeefbfab8ddb7751eafadd07d5e8efbd5b6d77ad6ebed7a83eda03fd41fea0dddaf7d776ad183daea31ffd6d7ff55f07803d580f56ddffaf6bedaffeffeabbeafbdbdbaf7ddbdbeaf7af5bed07abad6d37f55d5d5ddbaeb7aeef5001a37df6bafab6d1ded6b5b6bfeffdab63efbbfeb5f6fad6d76da3ada376aeedddbd777bbdefab41f7af6beda3b5f6dad7d5f6d35 = true := by
  apply test_of_residual .ordinary 8521 0x76b83da03efb8031e803a3bb5d41bb7ddfbdabaebbbeaeae800c6fed5d5dea03f7ea3daeba3bbd5d1d758faefa00dbeefadbeeefbfab8ddb7751eafadd07d5e8efbd5b6d77ad6ebed7a83eda03fd41fea0dddaf7d776ad183daea31ffd6d7ff55f07803d580f56ddffaf6bedaffeffeabbeafbdbdbaf7ddbdbeaf7af5bed07abad6d37f55d5d5ddbaeb7aeef5001a37df6bafab6d1ded6b5b6bfeffdab63efbbfeb5f6fad6d76da3ada376aeedddbd777bbdefab41f7af6beda3b5f6dad7d5f6d35
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [cutoff_exact]
    have h := residual_closed
    rw [initial] at h
    exact h

theorem closed : (searchMode 8521 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052Session026b.Row759
