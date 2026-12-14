import lemmas.E1052Session5a57.Row699.Segment00
import lemmas.E1052Session5a57.Row699.Segment01
import lemmas.E1052Session5a57.Row699.Segment02
import lemmas.E1052Session5a57.Row699.Segment03
import lemmas.E1052Session5a57.Row699.Segment04
import lemmas.E1052Session5a57.Row699.Segment05
import lemmas.E1052Session5a57.Row699.Segment06
import lemmas.E1052Session5a57.Row699.Segment07
import lemmas.E1052Session5a57.Row699.Segment08
import lemmas.E1052Session5a57.Row699.Segment09
import lemmas.E1052Session5a57.Row699.Segment10
import lemmas.E1052Session5a57.Row699.Segment11
import lemmas.E1052Session5a57.Row699.Segment12
import lemmas.E1052Session5a57.Row699.Segment13
import lemmas.E1052Session5a57.Row699.Segment14
import lemmas.E1052Session5a57.Row699.Segment15
import lemmas.E1052Session5a57.Row699.Segment16
import lemmas.E1052Session5a57.Row699.Segment17
import lemmas.E1052Session5a57.Row699.Segment18
import lemmas.E1052Session5a57.Row699.Segment19
import lemmas.E1052Session5a57.Row699.Segment20
import lemmas.E1052Session5a57.Row699.Segment21
import lemmas.E1052Session5a57.Row699.Segment22
import lemmas.E1052Session5a57.Row699.Segment23
import lemmas.E1052Session5a57.Row699.Segment24

/-!
Exact original E1052 H3 manifest row699, sixHoles19913, position60.
Session: sess-20261214-0558-5a57.
The original numerical search/certificate retains the credits in
PureNumericDefault.  Residual composition and cached adapter are by f2f3.
Literal segmentation template by session7a76; exact row699 adaptation by session5a57.
Generated data is untrusted; each transition is proved by decide +kernel.
-/

namespace E1052Session5a57.Row699

open WitegForest WitegNumericInstructions WitegRejectedCover
open H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem residual_closed : rowResidual cursor00 = some 0 := by
  calc
    rowResidual cursor00 = rowResidual cursor01 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19913 53 .sixHoles
        72057594037927936 32 cursor00 cursor01 segment00
    _ = rowResidual cursor02 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19913 53 .sixHoles
        72057594037927936 32 cursor01 cursor02 segment01
    _ = rowResidual cursor03 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19913 53 .sixHoles
        72057594037927936 32 cursor02 cursor03 segment02
    _ = rowResidual cursor04 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19913 53 .sixHoles
        72057594037927936 32 cursor03 cursor04 segment03
    _ = rowResidual cursor05 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19913 53 .sixHoles
        72057594037927936 32 cursor04 cursor05 segment04
    _ = rowResidual cursor06 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19913 53 .sixHoles
        72057594037927936 32 cursor05 cursor06 segment05
    _ = rowResidual cursor07 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19913 53 .sixHoles
        72057594037927936 32 cursor06 cursor07 segment06
    _ = rowResidual cursor08 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19913 53 .sixHoles
        72057594037927936 32 cursor07 cursor08 segment07
    _ = rowResidual cursor09 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19913 53 .sixHoles
        72057594037927936 32 cursor08 cursor09 segment08
    _ = rowResidual cursor10 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19913 53 .sixHoles
        72057594037927936 32 cursor09 cursor10 segment09
    _ = rowResidual cursor11 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19913 53 .sixHoles
        72057594037927936 32 cursor10 cursor11 segment10
    _ = rowResidual cursor12 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19913 53 .sixHoles
        72057594037927936 32 cursor11 cursor12 segment11
    _ = rowResidual cursor13 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19913 53 .sixHoles
        72057594037927936 32 cursor12 cursor13 segment12
    _ = rowResidual cursor14 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19913 53 .sixHoles
        72057594037927936 32 cursor13 cursor14 segment13
    _ = rowResidual cursor15 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19913 53 .sixHoles
        72057594037927936 32 cursor14 cursor15 segment14
    _ = rowResidual cursor16 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19913 53 .sixHoles
        72057594037927936 32 cursor15 cursor16 segment15
    _ = rowResidual cursor17 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19913 53 .sixHoles
        72057594037927936 32 cursor16 cursor17 segment16
    _ = rowResidual cursor18 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19913 53 .sixHoles
        72057594037927936 32 cursor17 cursor18 segment17
    _ = rowResidual cursor19 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19913 53 .sixHoles
        72057594037927936 32 cursor18 cursor19 segment18
    _ = rowResidual cursor20 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19913 53 .sixHoles
        72057594037927936 32 cursor19 cursor20 segment19
    _ = rowResidual cursor21 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19913 53 .sixHoles
        72057594037927936 32 cursor20 cursor21 segment20
    _ = rowResidual cursor22 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19913 53 .sixHoles
        72057594037927936 32 cursor21 cursor22 segment21
    _ = rowResidual cursor23 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19913 53 .sixHoles
        72057594037927936 32 cursor22 cursor23 segment22
    _ = rowResidual cursor24 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19913 53 .sixHoles
        72057594037927936 32 cursor23 cursor24 segment23
    _ = rowResidual cursor25 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19913 53 .sixHoles
        72057594037927936 32 cursor24 cursor25 segment24
    _ = some 0 := rfl

theorem position : sixHoleRows[60]? = some 19913 ∧
    sixHolesCells[60]? = some 0x1e003efabedad83e83f57b5bf5f5683feae8eba00000f6d1f5affab63eb5d7dabfed58efabb75f57683ada0ffbfeffbfeffb51fbeaedb41d60fb757756bead1daedf6ea00000e838ebaf6f51b80eff57fab6fa8ea3ed5d75ddb7dbfeddb7dba8eb5aeddf7ddf7befbee0eb5d6edefbeefbb7befb7fd7fdff6aeddb5d5ddbdebbbddef7d5a37db6b5b38 := by decide +kernel

theorem accepted : test .sixHoles 19913 0x1e003efabedad83e83f57b5bf5f5683feae8eba00000f6d1f5affab63eb5d7dabfed58efabb75f57683ada0ffbfeffbfeffb51fbeaedb41d60fb757756bead1daedf6ea00000e838ebaf6f51b80eff57fab6fa8ea3ed5d75ddb7dbfeddb7dba8eb5aeddf7ddf7befbee0eb5d6edefbeefbb7befb7fd7fdff6aeddb5d5ddbdebbbddef7d5a37db6b5b38 = true := by
  apply test_of_residual .sixHoles 19913 0x1e003efabedad83e83f57b5bf5f5683feae8eba00000f6d1f5affab63eb5d7dabfed58efabb75f57683ada0ffbfeffbfeffb51fbeaedb41d60fb757756bead1daedf6ea00000e838ebaf6f51b80eff57fab6fa8ea3ed5d75ddb7dbfeddb7dba8eb5aeddf7ddf7befbee0eb5d6edefbeefbb7befb7fd7fdff6aeddb5d5ddbdebbbddef7d5a37db6b5b38
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [cutoff_exact]
    have h := residual_closed
    rw [initial] at h
    exact h

theorem closed : (searchMode 19913 53 .sixHoles).unresolved = 0 :=
  single _ _ _ accepted

end E1052Session5a57.Row699
