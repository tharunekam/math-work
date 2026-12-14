import lemmas.E1052Session026b.Row736.Segment00
import lemmas.E1052Session026b.Row736.Segment01
import lemmas.E1052Session026b.Row736.Segment02
import lemmas.E1052Session026b.Row736.Segment03
import lemmas.E1052Session026b.Row736.Segment04
import lemmas.E1052Session026b.Row736.Segment05
import lemmas.E1052Session026b.Row736.Segment06
import lemmas.E1052Session026b.Row736.Segment07
import lemmas.E1052Session026b.Row736.Segment08
import lemmas.E1052Session026b.Row736.Segment09
import lemmas.E1052Session026b.Row736.Segment10
import lemmas.E1052Session026b.Row736.Segment11
import lemmas.E1052Session026b.Row736.Segment12
import lemmas.E1052Session026b.Row736.Segment13
import lemmas.E1052Session026b.Row736.Segment14
import lemmas.E1052Session026b.Row736.Segment15
import lemmas.E1052Session026b.Row736.Segment16
import lemmas.E1052Session026b.Row736.Segment17
import lemmas.E1052Session026b.Row736.Segment18
import lemmas.E1052Session026b.Row736.Segment19
import lemmas.E1052Session026b.Row736.Segment20
import lemmas.E1052Session026b.Row736.Segment21
import lemmas.E1052Session026b.Row736.Segment22
import lemmas.E1052Session026b.Row736.Segment23
import lemmas.E1052Session026b.Row736.Segment24
import lemmas.E1052Session026b.Row736.Segment25
import lemmas.E1052Session026b.Row736.Segment26
import lemmas.E1052Session026b.Row736.Segment27
import lemmas.E1052Session026b.Row736.Segment28
import lemmas.E1052Session026b.Row736.Segment29

/-!
Exact original E1052 H3 manifest row736, ordinary19853, position640.
Session: sess-20261214-0607-026b.
The original numerical search/certificate retains the credits in
PureNumericDefault.  Residual composition and cached adapter are by f2f3.
Full-cursor segmentation method is by session7a76; exact row736 by session026b.
Generated data is untrusted; each transition is proved by decide +kernel.
-/

namespace E1052Session026b.Row736

open WitegForest WitegNumericInstructions WitegRejectedCover
open H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem residual_closed : rowResidual cursor00 = some 0 := by
  calc
    rowResidual cursor00 = rowResidual cursor01 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19853 53 .ordinary
        140737488355328 32 cursor00 cursor01 segment00
    _ = rowResidual cursor02 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19853 53 .ordinary
        140737488355328 32 cursor01 cursor02 segment01
    _ = rowResidual cursor03 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19853 53 .ordinary
        140737488355328 32 cursor02 cursor03 segment02
    _ = rowResidual cursor04 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19853 53 .ordinary
        140737488355328 32 cursor03 cursor04 segment03
    _ = rowResidual cursor05 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19853 53 .ordinary
        140737488355328 32 cursor04 cursor05 segment04
    _ = rowResidual cursor06 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19853 53 .ordinary
        140737488355328 32 cursor05 cursor06 segment05
    _ = rowResidual cursor07 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19853 53 .ordinary
        140737488355328 32 cursor06 cursor07 segment06
    _ = rowResidual cursor08 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19853 53 .ordinary
        140737488355328 32 cursor07 cursor08 segment07
    _ = rowResidual cursor09 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19853 53 .ordinary
        140737488355328 32 cursor08 cursor09 segment08
    _ = rowResidual cursor10 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19853 53 .ordinary
        140737488355328 32 cursor09 cursor10 segment09
    _ = rowResidual cursor11 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19853 53 .ordinary
        140737488355328 32 cursor10 cursor11 segment10
    _ = rowResidual cursor12 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19853 53 .ordinary
        140737488355328 32 cursor11 cursor12 segment11
    _ = rowResidual cursor13 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19853 53 .ordinary
        140737488355328 32 cursor12 cursor13 segment12
    _ = rowResidual cursor14 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19853 53 .ordinary
        140737488355328 32 cursor13 cursor14 segment13
    _ = rowResidual cursor15 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19853 53 .ordinary
        140737488355328 32 cursor14 cursor15 segment14
    _ = rowResidual cursor16 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19853 53 .ordinary
        140737488355328 32 cursor15 cursor16 segment15
    _ = rowResidual cursor17 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19853 53 .ordinary
        140737488355328 32 cursor16 cursor17 segment16
    _ = rowResidual cursor18 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19853 53 .ordinary
        140737488355328 32 cursor17 cursor18 segment17
    _ = rowResidual cursor19 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19853 53 .ordinary
        140737488355328 32 cursor18 cursor19 segment18
    _ = rowResidual cursor20 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19853 53 .ordinary
        140737488355328 32 cursor19 cursor20 segment19
    _ = rowResidual cursor21 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19853 53 .ordinary
        140737488355328 32 cursor20 cursor21 segment20
    _ = rowResidual cursor22 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19853 53 .ordinary
        140737488355328 32 cursor21 cursor22 segment21
    _ = rowResidual cursor23 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19853 53 .ordinary
        140737488355328 32 cursor22 cursor23 segment22
    _ = rowResidual cursor24 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19853 53 .ordinary
        140737488355328 32 cursor23 cursor24 segment23
    _ = rowResidual cursor25 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19853 53 .ordinary
        140737488355328 32 cursor24 cursor25 segment24
    _ = rowResidual cursor26 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19853 53 .ordinary
        140737488355328 32 cursor25 cursor26 segment25
    _ = rowResidual cursor27 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19853 53 .ordinary
        140737488355328 32 cursor26 cursor27 segment26
    _ = rowResidual cursor28 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19853 53 .ordinary
        140737488355328 32 cursor27 cursor28 segment27
    _ = rowResidual cursor29 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19853 53 .ordinary
        140737488355328 32 cursor28 cursor29 segment28
    _ = rowResidual cursor30 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 19853 53 .ordinary
        140737488355328 32 cursor29 cursor30 segment29
    _ = some 0 := rfl

theorem position : ordinaryRows[640]? = some 19853 ∧
    ordinaryCells[640]? = some 0x40fd75b6b6fd5d7ab80c7fd5ad0751ff56b47d1d7b58f6d6fa000ec7bf6b41daf7d5ff7fd5a249f56d00757d476b5dafb5f51faeb1bdac7dfe89d4ebdac7d7b75bbd7df683b5a3ad077ed6fb5a4eb5aeb5f577bfbfb501d5feffabb7beaead0f4775affffbfffeab6dda3b5b46dedef5dde03a09d1d69bda3feaffad63b7a3bb401eb18ddddbc007680fafadfdfdbffefee89b5ff6b5beff6fef76fbdf568c7db076ffb5aeadd2f := by decide +kernel

theorem accepted : test .ordinary 19853 0x40fd75b6b6fd5d7ab80c7fd5ad0751ff56b47d1d7b58f6d6fa000ec7bf6b41daf7d5ff7fd5a249f56d00757d476b5dafb5f51faeb1bdac7dfe89d4ebdac7d7b75bbd7df683b5a3ad077ed6fb5a4eb5aeb5f577bfbfb501d5feffabb7beaead0f4775affffbfffeab6dda3b5b46dedef5dde03a09d1d69bda3feaffad63b7a3bb401eb18ddddbc007680fafadfdfdbffefee89b5ff6b5beff6fef76fbdf568c7db076ffb5aeadd2f = true := by
  apply test_of_residual .ordinary 19853 0x40fd75b6b6fd5d7ab80c7fd5ad0751ff56b47d1d7b58f6d6fa000ec7bf6b41daf7d5ff7fd5a249f56d00757d476b5dafb5f51faeb1bdac7dfe89d4ebdac7d7b75bbd7df683b5a3ad077ed6fb5a4eb5aeb5f577bfbfb501d5feffabb7beaead0f4775affffbfffeab6dda3b5b46dedef5dde03a09d1d69bda3feaffad63b7a3bb401eb18ddddbc007680fafadfdfdbffefee89b5ff6b5beff6fef76fbdf568c7db076ffb5aeadd2f
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [cutoff_exact]
    have h := residual_closed
    rw [initial] at h
    exact h

theorem closed : (searchMode 19853 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052Session026b.Row736
