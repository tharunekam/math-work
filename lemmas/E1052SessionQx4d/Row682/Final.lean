import lemmas.E1052SessionQx4d.Row682.Segment00
import lemmas.E1052SessionQx4d.Row682.Segment01
import lemmas.E1052SessionQx4d.Row682.Segment02
import lemmas.E1052SessionQx4d.Row682.Segment03
import lemmas.E1052SessionQx4d.Row682.Segment04
import lemmas.E1052SessionQx4d.Row682.Segment05
import lemmas.E1052SessionQx4d.Row682.Segment06
import lemmas.E1052SessionQx4d.Row682.Segment07
import lemmas.E1052SessionQx4d.Row682.Segment08
import lemmas.E1052SessionQx4d.Row682.Segment09
import lemmas.E1052SessionQx4d.Row682.Segment10
import lemmas.E1052SessionQx4d.Row682.Segment11
import lemmas.E1052SessionQx4d.Row682.Segment12
import lemmas.E1052SessionQx4d.Row682.Segment13
import lemmas.E1052SessionQx4d.Row682.Segment14
import lemmas.E1052SessionQx4d.Row682.Segment15
import lemmas.E1052SessionQx4d.Row682.Segment16
import lemmas.E1052SessionQx4d.Row682.Segment17
import lemmas.E1052SessionQx4d.Row682.Segment18
import lemmas.E1052SessionQx4d.Row682.Segment19
import lemmas.E1052SessionQx4d.Row682.Segment20
import lemmas.E1052SessionQx4d.Row682.Segment21
import lemmas.E1052SessionQx4d.Row682.Segment22

/-!
Exact original E1052 H3 manifest row682, ordinary16381, position504.
Session: sess-20261214-0559-qx4d.
The original numerical search/certificate retains the credits in
PureNumericDefault.  Residual composition and cached adapter are by f2f3.
The verified row607 segmentation template is by session7a76.
This exact row adaptation is by sessionqx4d. All prior authors retain credit.
Generated data is untrusted; each transition is proved by decide +kernel.
-/

namespace E1052SessionQx4d.Row682

open WitegForest WitegNumericInstructions WitegRejectedCover
open H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem residual_closed : rowResidual cursor00 = some 0 := by
  calc
    rowResidual cursor00 = rowResidual cursor01 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 16381 53 .ordinary
        140737488355328 32 cursor00 cursor01 segment00
    _ = rowResidual cursor02 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 16381 53 .ordinary
        140737488355328 32 cursor01 cursor02 segment01
    _ = rowResidual cursor03 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 16381 53 .ordinary
        140737488355328 32 cursor02 cursor03 segment02
    _ = rowResidual cursor04 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 16381 53 .ordinary
        140737488355328 32 cursor03 cursor04 segment03
    _ = rowResidual cursor05 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 16381 53 .ordinary
        140737488355328 32 cursor04 cursor05 segment04
    _ = rowResidual cursor06 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 16381 53 .ordinary
        140737488355328 32 cursor05 cursor06 segment05
    _ = rowResidual cursor07 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 16381 53 .ordinary
        140737488355328 32 cursor06 cursor07 segment06
    _ = rowResidual cursor08 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 16381 53 .ordinary
        140737488355328 32 cursor07 cursor08 segment07
    _ = rowResidual cursor09 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 16381 53 .ordinary
        140737488355328 32 cursor08 cursor09 segment08
    _ = rowResidual cursor10 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 16381 53 .ordinary
        140737488355328 32 cursor09 cursor10 segment09
    _ = rowResidual cursor11 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 16381 53 .ordinary
        140737488355328 32 cursor10 cursor11 segment10
    _ = rowResidual cursor12 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 16381 53 .ordinary
        140737488355328 32 cursor11 cursor12 segment11
    _ = rowResidual cursor13 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 16381 53 .ordinary
        140737488355328 32 cursor12 cursor13 segment12
    _ = rowResidual cursor14 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 16381 53 .ordinary
        140737488355328 32 cursor13 cursor14 segment13
    _ = rowResidual cursor15 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 16381 53 .ordinary
        140737488355328 32 cursor14 cursor15 segment14
    _ = rowResidual cursor16 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 16381 53 .ordinary
        140737488355328 32 cursor15 cursor16 segment15
    _ = rowResidual cursor17 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 16381 53 .ordinary
        140737488355328 32 cursor16 cursor17 segment16
    _ = rowResidual cursor18 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 16381 53 .ordinary
        140737488355328 32 cursor17 cursor18 segment17
    _ = rowResidual cursor19 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 16381 53 .ordinary
        140737488355328 32 cursor18 cursor19 segment18
    _ = rowResidual cursor20 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 16381 53 .ordinary
        140737488355328 32 cursor19 cursor20 segment19
    _ = rowResidual cursor21 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 16381 53 .ordinary
        140737488355328 32 cursor20 cursor21 segment20
    _ = rowResidual cursor22 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 16381 53 .ordinary
        140737488355328 32 cursor21 cursor22 segment21
    _ = rowResidual cursor23 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 16381 53 .ordinary
        140737488355328 32 cursor22 cursor23 segment22
    _ = some 0 := rfl

theorem position : ordinaryRows[504]? = some 16381 ∧
    ordinaryCells[504]? = some 0x1b75ddaed7d476eed7db5f576ebab7d007ed1db7576eed1375dafbea00ebbeaedda3bdf51daeed0637d7db5f7d4775775aebb775d41f5def5f5f6d6d75aed76edaffae802751d1f51f5def4637a375daf6bb5ddb5dfeffafb7fdab75ebeaed001d6ebb75bb7680e3bb1dbbde3fdff577ad68ed6bdbdebbbddef7d5a37db6b5b2f := by decide +kernel

theorem accepted : test .ordinary 16381 0x1b75ddaed7d476eed7db5f576ebab7d007ed1db7576eed1375dafbea00ebbeaedda3bdf51daeed0637d7db5f7d4775775aebb775d41f5def5f5f6d6d75aed76edaffae802751d1f51f5def4637a375daf6bb5ddb5dfeffafb7fdab75ebeaed001d6ebb75bb7680e3bb1dbbde3fdff577ad68ed6bdbdebbbddef7d5a37db6b5b2f = true := by
  apply test_of_residual .ordinary 16381 0x1b75ddaed7d476eed7db5f576ebab7d007ed1db7576eed1375dafbea00ebbeaedda3bdf51daeed0637d7db5f7d4775775aebb775d41f5def5f5f6d6d75aed76edaffae802751d1f51f5def4637a375daf6bb5ddb5dfeffafb7fdab75ebeaed001d6ebb75bb7680e3bb1dbbde3fdff577ad68ed6bdbdebbbddef7d5a37db6b5b2f
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [cutoff_exact]
    have h := residual_closed
    rw [initial] at h
    exact h

theorem closed : (searchMode 16381 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052SessionQx4d.Row682
