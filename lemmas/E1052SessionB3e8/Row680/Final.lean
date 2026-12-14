import lemmas.E1052SessionB3e8.Row680.Segment00
import lemmas.E1052SessionB3e8.Row680.Segment01
import lemmas.E1052SessionB3e8.Row680.Segment02
import lemmas.E1052SessionB3e8.Row680.Segment03
import lemmas.E1052SessionB3e8.Row680.Segment04
import lemmas.E1052SessionB3e8.Row680.Segment05
import lemmas.E1052SessionB3e8.Row680.Segment06
import lemmas.E1052SessionB3e8.Row680.Segment07
import lemmas.E1052SessionB3e8.Row680.Segment08
import lemmas.E1052SessionB3e8.Row680.Segment09
import lemmas.E1052SessionB3e8.Row680.Segment10
import lemmas.E1052SessionB3e8.Row680.Segment11
import lemmas.E1052SessionB3e8.Row680.Segment12
import lemmas.E1052SessionB3e8.Row680.Segment13
import lemmas.E1052SessionB3e8.Row680.Segment14
import lemmas.E1052SessionB3e8.Row680.Segment15
import lemmas.E1052SessionB3e8.Row680.Segment16
import lemmas.E1052SessionB3e8.Row680.Segment17
import lemmas.E1052SessionB3e8.Row680.Segment18
import lemmas.E1052SessionB3e8.Row680.Segment19
import lemmas.E1052SessionB3e8.Row680.Segment20
import lemmas.E1052SessionB3e8.Row680.Segment21

/-!
Exact original E1052 H3 manifest row680, ordinary10337, position265.
Session: sess-20261214-0606-b3e8.
The original numerical search/certificate retains the credits in
PureNumericDefault.  Residual composition and cached adapter are by f2f3.
Original full-cursor generator: session7a76. Row680 adaptation: sessionb3e8.
Generated data is untrusted; each transition is proved by decide +kernel.
-/

namespace E1052SessionB3e8.Row680

open WitegForest WitegNumericInstructions WitegRejectedCover
open H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem residual_closed : rowResidual cursor00 = some 0 := by
  calc
    rowResidual cursor00 = rowResidual cursor01 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 10337 53 .ordinary
        9007199254740992 32 cursor00 cursor01 segment00
    _ = rowResidual cursor02 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 10337 53 .ordinary
        9007199254740992 32 cursor01 cursor02 segment01
    _ = rowResidual cursor03 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 10337 53 .ordinary
        9007199254740992 32 cursor02 cursor03 segment02
    _ = rowResidual cursor04 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 10337 53 .ordinary
        9007199254740992 32 cursor03 cursor04 segment03
    _ = rowResidual cursor05 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 10337 53 .ordinary
        9007199254740992 32 cursor04 cursor05 segment04
    _ = rowResidual cursor06 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 10337 53 .ordinary
        9007199254740992 32 cursor05 cursor06 segment05
    _ = rowResidual cursor07 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 10337 53 .ordinary
        9007199254740992 32 cursor06 cursor07 segment06
    _ = rowResidual cursor08 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 10337 53 .ordinary
        9007199254740992 32 cursor07 cursor08 segment07
    _ = rowResidual cursor09 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 10337 53 .ordinary
        9007199254740992 32 cursor08 cursor09 segment08
    _ = rowResidual cursor10 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 10337 53 .ordinary
        9007199254740992 32 cursor09 cursor10 segment09
    _ = rowResidual cursor11 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 10337 53 .ordinary
        9007199254740992 32 cursor10 cursor11 segment10
    _ = rowResidual cursor12 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 10337 53 .ordinary
        9007199254740992 32 cursor11 cursor12 segment11
    _ = rowResidual cursor13 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 10337 53 .ordinary
        9007199254740992 32 cursor12 cursor13 segment12
    _ = rowResidual cursor14 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 10337 53 .ordinary
        9007199254740992 32 cursor13 cursor14 segment13
    _ = rowResidual cursor15 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 10337 53 .ordinary
        9007199254740992 32 cursor14 cursor15 segment14
    _ = rowResidual cursor16 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 10337 53 .ordinary
        9007199254740992 32 cursor15 cursor16 segment15
    _ = rowResidual cursor17 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 10337 53 .ordinary
        9007199254740992 32 cursor16 cursor17 segment16
    _ = rowResidual cursor18 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 10337 53 .ordinary
        9007199254740992 32 cursor17 cursor18 segment17
    _ = rowResidual cursor19 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 10337 53 .ordinary
        9007199254740992 32 cursor18 cursor19 segment18
    _ = rowResidual cursor20 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 10337 53 .ordinary
        9007199254740992 32 cursor19 cursor20 segment19
    _ = rowResidual cursor21 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 10337 53 .ordinary
        9007199254740992 32 cursor20 cursor21 segment20
    _ = rowResidual cursor22 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 10337 53 .ordinary
        9007199254740992 32 cursor21 cursor22 segment21
    _ = some 0 := rfl

theorem position : ordinaryRows[265]? = some 10337 ∧
    ordinaryCells[265]? = some 0x1dffbffaba83aa718ee3b5db5b7df7d5aeb77407fd6bb4077beafbeaed7db5d6bad7bad7d75a37b476ba9effaffb51bad76beaed0001da3d5b4013d7507ad75efadaefd5d5d00741d475007ad7d6d7d5d5d6f55d6d1f56bd8eba3aebbb7eaf5ebedff5aedddbd7f6bdbdf7aeef75d77abaf6df7bdeef7fab406df6fb6fab5b35 := by decide +kernel

theorem accepted : test .ordinary 10337 0x1dffbffaba83aa718ee3b5db5b7df7d5aeb77407fd6bb4077beafbeaed7db5d6bad7bad7d75a37b476ba9effaffb51bad76beaed0001da3d5b4013d7507ad75efadaefd5d5d00741d475007ad7d6d7d5d5d6f55d6d1f56bd8eba3aebbb7eaf5ebedff5aedddbd7f6bdbdf7aeef75d77abaf6df7bdeef7fab406df6fb6fab5b35 = true := by
  apply test_of_residual .ordinary 10337 0x1dffbffaba83aa718ee3b5db5b7df7d5aeb77407fd6bb4077beafbeaed7db5d6bad7bad7d75a37b476ba9effaffb51bad76beaed0001da3d5b4013d7507ad75efadaefd5d5d00741d475007ad7d6d7d5d5d6f55d6d1f56bd8eba3aebbb7eaf5ebedff5aedddbd7f6bdbdf7aeef75d77abaf6df7bdeef7fab406df6fb6fab5b35
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [cutoff_exact]
    have h := residual_closed
    rw [initial] at h
    exact h

theorem closed : (searchMode 10337 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052SessionB3e8.Row680
