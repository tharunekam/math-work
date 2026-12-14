import lemmas.E1052Session5a57.Row725.Segment00
import lemmas.E1052Session5a57.Row725.Segment01
import lemmas.E1052Session5a57.Row725.Segment02
import lemmas.E1052Session5a57.Row725.Segment03
import lemmas.E1052Session5a57.Row725.Segment04
import lemmas.E1052Session5a57.Row725.Segment05
import lemmas.E1052Session5a57.Row725.Segment06
import lemmas.E1052Session5a57.Row725.Segment07
import lemmas.E1052Session5a57.Row725.Segment08
import lemmas.E1052Session5a57.Row725.Segment09
import lemmas.E1052Session5a57.Row725.Segment10
import lemmas.E1052Session5a57.Row725.Segment11
import lemmas.E1052Session5a57.Row725.Segment12
import lemmas.E1052Session5a57.Row725.Segment13
import lemmas.E1052Session5a57.Row725.Segment14
import lemmas.E1052Session5a57.Row725.Segment15
import lemmas.E1052Session5a57.Row725.Segment16
import lemmas.E1052Session5a57.Row725.Segment17
import lemmas.E1052Session5a57.Row725.Segment18
import lemmas.E1052Session5a57.Row725.Segment19
import lemmas.E1052Session5a57.Row725.Segment20
import lemmas.E1052Session5a57.Row725.Segment21
import lemmas.E1052Session5a57.Row725.Segment22
import lemmas.E1052Session5a57.Row725.Segment23
import lemmas.E1052Session5a57.Row725.Segment24
import lemmas.E1052Session5a57.Row725.Segment25
import lemmas.E1052Session5a57.Row725.Segment26
import lemmas.E1052Session5a57.Row725.Segment27

/-!
Exact original E1052 H3 manifest row725, sixHoles2957, position3.
Session: sess-20261214-0558-5a57.
The original numerical search/certificate retains the credits in
PureNumericDefault.  Residual composition and cached adapter are by f2f3.
Literal segmentation template by session7a76; exact row725 adaptation by session5a57.
Generated data is untrusted; each transition is proved by decide +kernel.
-/

namespace E1052Session5a57.Row725

open WitegForest WitegNumericInstructions WitegRejectedCover
open H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem residual_closed : rowResidual cursor00 = some 0 := by
  calc
    rowResidual cursor00 = rowResidual cursor01 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 2957 53 .sixHoles
        36028797018963968 32 cursor00 cursor01 segment00
    _ = rowResidual cursor02 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 2957 53 .sixHoles
        36028797018963968 32 cursor01 cursor02 segment01
    _ = rowResidual cursor03 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 2957 53 .sixHoles
        36028797018963968 32 cursor02 cursor03 segment02
    _ = rowResidual cursor04 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 2957 53 .sixHoles
        36028797018963968 32 cursor03 cursor04 segment03
    _ = rowResidual cursor05 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 2957 53 .sixHoles
        36028797018963968 32 cursor04 cursor05 segment04
    _ = rowResidual cursor06 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 2957 53 .sixHoles
        36028797018963968 32 cursor05 cursor06 segment05
    _ = rowResidual cursor07 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 2957 53 .sixHoles
        36028797018963968 32 cursor06 cursor07 segment06
    _ = rowResidual cursor08 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 2957 53 .sixHoles
        36028797018963968 32 cursor07 cursor08 segment07
    _ = rowResidual cursor09 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 2957 53 .sixHoles
        36028797018963968 32 cursor08 cursor09 segment08
    _ = rowResidual cursor10 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 2957 53 .sixHoles
        36028797018963968 32 cursor09 cursor10 segment09
    _ = rowResidual cursor11 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 2957 53 .sixHoles
        36028797018963968 32 cursor10 cursor11 segment10
    _ = rowResidual cursor12 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 2957 53 .sixHoles
        36028797018963968 32 cursor11 cursor12 segment11
    _ = rowResidual cursor13 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 2957 53 .sixHoles
        36028797018963968 32 cursor12 cursor13 segment12
    _ = rowResidual cursor14 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 2957 53 .sixHoles
        36028797018963968 32 cursor13 cursor14 segment13
    _ = rowResidual cursor15 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 2957 53 .sixHoles
        36028797018963968 32 cursor14 cursor15 segment14
    _ = rowResidual cursor16 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 2957 53 .sixHoles
        36028797018963968 32 cursor15 cursor16 segment15
    _ = rowResidual cursor17 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 2957 53 .sixHoles
        36028797018963968 32 cursor16 cursor17 segment16
    _ = rowResidual cursor18 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 2957 53 .sixHoles
        36028797018963968 32 cursor17 cursor18 segment17
    _ = rowResidual cursor19 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 2957 53 .sixHoles
        36028797018963968 32 cursor18 cursor19 segment18
    _ = rowResidual cursor20 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 2957 53 .sixHoles
        36028797018963968 32 cursor19 cursor20 segment19
    _ = rowResidual cursor21 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 2957 53 .sixHoles
        36028797018963968 32 cursor20 cursor21 segment20
    _ = rowResidual cursor22 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 2957 53 .sixHoles
        36028797018963968 32 cursor21 cursor22 segment21
    _ = rowResidual cursor23 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 2957 53 .sixHoles
        36028797018963968 32 cursor22 cursor23 segment22
    _ = rowResidual cursor24 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 2957 53 .sixHoles
        36028797018963968 32 cursor23 cursor24 segment23
    _ = rowResidual cursor25 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 2957 53 .sixHoles
        36028797018963968 32 cursor24 cursor25 segment24
    _ = rowResidual cursor26 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 2957 53 .sixHoles
        36028797018963968 32 cursor25 cursor26 segment25
    _ = rowResidual cursor27 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 2957 53 .sixHoles
        36028797018963968 32 cursor26 cursor27 segment26
    _ = rowResidual cursor28 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 2957 53 .sixHoles
        36028797018963968 32 cursor27 cursor28 segment27
    _ = some 0 := rfl

theorem position : sixHoleRows[3]? = some 2957 ∧
    sixHolesCells[3]? = some 0xf0001f501defa80eeb7d58da0ef56eb7bddfea03b77deadd75b68efabdbeaeefd07affbfeaeaeefaffb7db5077a3ad75efbea0faf5f7d5f6ddb5f575076bd6d83ed6f46f5f55ff7fdff6ad75bb4006eb7dbad6f463eadebf6eb5bd7d400701c1df57d7fa0eebadda3eaddafa3baddafafadff7fda3a36bf56dafd7fbfffebfffed7df57fffdb7f7f5d7da8dbdbdebbbdf7bead06fb6d6bb5ded37 := by decide +kernel

theorem accepted : test .sixHoles 2957 0xf0001f501defa80eeb7d58da0ef56eb7bddfea03b77deadd75b68efabdbeaeefd07affbfeaeaeefaffb7db5077a3ad75efbea0faf5f7d5f6ddb5f575076bd6d83ed6f46f5f55ff7fdff6ad75bb4006eb7dbad6f463eadebf6eb5bd7d400701c1df57d7fa0eebadda3eaddafa3baddafafadff7fda3a36bf56dafd7fbfffebfffed7df57fffdb7f7f5d7da8dbdbdebbbdf7bead06fb6d6bb5ded37 = true := by
  apply test_of_residual .sixHoles 2957 0xf0001f501defa80eeb7d58da0ef56eb7bddfea03b77deadd75b68efabdbeaeefd07affbfeaeaeefaffb7db5077a3ad75efbea0faf5f7d5f6ddb5f575076bd6d83ed6f46f5f55ff7fdff6ad75bb4006eb7dbad6f463eadebf6eb5bd7d400701c1df57d7fa0eebadda3eaddafa3baddafafadff7fda3a36bf56dafd7fbfffebfffed7df57fffdb7f7f5d7da8dbdbdebbbdf7bead06fb6d6bb5ded37
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [cutoff_exact]
    have h := residual_closed
    rw [initial] at h
    exact h

theorem closed : (searchMode 2957 53 .sixHoles).unresolved = 0 :=
  single _ _ _ accepted

end E1052Session5a57.Row725
