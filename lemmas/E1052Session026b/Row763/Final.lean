import lemmas.E1052Session026b.Row763.Segment00
import lemmas.E1052Session026b.Row763.Segment01
import lemmas.E1052Session026b.Row763.Segment02
import lemmas.E1052Session026b.Row763.Segment03
import lemmas.E1052Session026b.Row763.Segment04
import lemmas.E1052Session026b.Row763.Segment05
import lemmas.E1052Session026b.Row763.Segment06
import lemmas.E1052Session026b.Row763.Segment07
import lemmas.E1052Session026b.Row763.Segment08
import lemmas.E1052Session026b.Row763.Segment09
import lemmas.E1052Session026b.Row763.Segment10
import lemmas.E1052Session026b.Row763.Segment11
import lemmas.E1052Session026b.Row763.Segment12
import lemmas.E1052Session026b.Row763.Segment13
import lemmas.E1052Session026b.Row763.Segment14
import lemmas.E1052Session026b.Row763.Segment15
import lemmas.E1052Session026b.Row763.Segment16
import lemmas.E1052Session026b.Row763.Segment17
import lemmas.E1052Session026b.Row763.Segment18
import lemmas.E1052Session026b.Row763.Segment19
import lemmas.E1052Session026b.Row763.Segment20
import lemmas.E1052Session026b.Row763.Segment21
import lemmas.E1052Session026b.Row763.Segment22
import lemmas.E1052Session026b.Row763.Segment23
import lemmas.E1052Session026b.Row763.Segment24
import lemmas.E1052Session026b.Row763.Segment25
import lemmas.E1052Session026b.Row763.Segment26
import lemmas.E1052Session026b.Row763.Segment27
import lemmas.E1052Session026b.Row763.Segment28
import lemmas.E1052Session026b.Row763.Segment29
import lemmas.E1052Session026b.Row763.Segment30
import lemmas.E1052Session026b.Row763.Segment31
import lemmas.E1052Session026b.Row763.Segment32
import lemmas.E1052Session026b.Row763.Segment33
import lemmas.E1052Session026b.Row763.Segment34
import lemmas.E1052Session026b.Row763.Segment35

/-!
Exact original E1052 H3 manifest row763, ordinary7229, position152.
Session: sess-20261214-0607-026b.
The original numerical search/certificate retains the credits in
PureNumericDefault.  Residual composition and cached adapter are by f2f3.
Full-cursor segmentation method is by session7a76; exact row763 by session026b.
Generated data is untrusted; each transition is proved by decide +kernel.
-/

namespace E1052Session026b.Row763

open WitegForest WitegNumericInstructions WitegRejectedCover
open H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem residual_closed : rowResidual cursor00 = some 0 := by
  calc
    rowResidual cursor00 = rowResidual cursor01 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7229 53 .ordinary
        562949953421312 32 cursor00 cursor01 segment00
    _ = rowResidual cursor02 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7229 53 .ordinary
        562949953421312 32 cursor01 cursor02 segment01
    _ = rowResidual cursor03 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7229 53 .ordinary
        562949953421312 32 cursor02 cursor03 segment02
    _ = rowResidual cursor04 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7229 53 .ordinary
        562949953421312 32 cursor03 cursor04 segment03
    _ = rowResidual cursor05 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7229 53 .ordinary
        562949953421312 32 cursor04 cursor05 segment04
    _ = rowResidual cursor06 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7229 53 .ordinary
        562949953421312 32 cursor05 cursor06 segment05
    _ = rowResidual cursor07 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7229 53 .ordinary
        562949953421312 32 cursor06 cursor07 segment06
    _ = rowResidual cursor08 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7229 53 .ordinary
        562949953421312 32 cursor07 cursor08 segment07
    _ = rowResidual cursor09 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7229 53 .ordinary
        562949953421312 32 cursor08 cursor09 segment08
    _ = rowResidual cursor10 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7229 53 .ordinary
        562949953421312 32 cursor09 cursor10 segment09
    _ = rowResidual cursor11 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7229 53 .ordinary
        562949953421312 32 cursor10 cursor11 segment10
    _ = rowResidual cursor12 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7229 53 .ordinary
        562949953421312 32 cursor11 cursor12 segment11
    _ = rowResidual cursor13 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7229 53 .ordinary
        562949953421312 32 cursor12 cursor13 segment12
    _ = rowResidual cursor14 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7229 53 .ordinary
        562949953421312 32 cursor13 cursor14 segment13
    _ = rowResidual cursor15 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7229 53 .ordinary
        562949953421312 32 cursor14 cursor15 segment14
    _ = rowResidual cursor16 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7229 53 .ordinary
        562949953421312 32 cursor15 cursor16 segment15
    _ = rowResidual cursor17 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7229 53 .ordinary
        562949953421312 32 cursor16 cursor17 segment16
    _ = rowResidual cursor18 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7229 53 .ordinary
        562949953421312 32 cursor17 cursor18 segment17
    _ = rowResidual cursor19 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7229 53 .ordinary
        562949953421312 32 cursor18 cursor19 segment18
    _ = rowResidual cursor20 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7229 53 .ordinary
        562949953421312 32 cursor19 cursor20 segment19
    _ = rowResidual cursor21 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7229 53 .ordinary
        562949953421312 32 cursor20 cursor21 segment20
    _ = rowResidual cursor22 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7229 53 .ordinary
        562949953421312 32 cursor21 cursor22 segment21
    _ = rowResidual cursor23 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7229 53 .ordinary
        562949953421312 32 cursor22 cursor23 segment22
    _ = rowResidual cursor24 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7229 53 .ordinary
        562949953421312 32 cursor23 cursor24 segment23
    _ = rowResidual cursor25 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7229 53 .ordinary
        562949953421312 32 cursor24 cursor25 segment24
    _ = rowResidual cursor26 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7229 53 .ordinary
        562949953421312 32 cursor25 cursor26 segment25
    _ = rowResidual cursor27 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7229 53 .ordinary
        562949953421312 32 cursor26 cursor27 segment26
    _ = rowResidual cursor28 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7229 53 .ordinary
        562949953421312 32 cursor27 cursor28 segment27
    _ = rowResidual cursor29 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7229 53 .ordinary
        562949953421312 32 cursor28 cursor29 segment28
    _ = rowResidual cursor30 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7229 53 .ordinary
        562949953421312 32 cursor29 cursor30 segment29
    _ = rowResidual cursor31 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7229 53 .ordinary
        562949953421312 32 cursor30 cursor31 segment30
    _ = rowResidual cursor32 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7229 53 .ordinary
        562949953421312 32 cursor31 cursor32 segment31
    _ = rowResidual cursor33 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7229 53 .ordinary
        562949953421312 32 cursor32 cursor33 segment32
    _ = rowResidual cursor34 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7229 53 .ordinary
        562949953421312 32 cursor33 cursor34 segment33
    _ = rowResidual cursor35 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7229 53 .ordinary
        562949953421312 32 cursor34 cursor35 segment34
    _ = rowResidual cursor36 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7229 53 .ordinary
        562949953421312 32 cursor35 cursor36 segment35
    _ = some 0 := rfl

theorem position : ordinaryRows[152]? = some 7229 ∧
    ordinaryCells[152]? = some 0x276b80038fab74637b77bfe80eb63ad6f7dff5f7afbdf7febefb5defefefedf7d5d40768e83d6fabbd7d6beac76daf41db5b71d01e375beadbadf1bd8dedf57f7dff7f7feab6f1b5ef6f57fd6edebd6fb401f5a341f5137401d1efaffb7fdb5a27bfeffbfea375dd77beaffbfeffb7d5b80d8ebad01f7ddf51d89deefa8e8f1fffe3aeaff5feffffaffffbfffeffffbfffeab75bb47fffdbbafab46dedef5dde3eadd5ddb1bd777bef7d5a30004f07576beaed7a3fdff57bded5d1bd6d7db7db6b5b31 := by decide +kernel

theorem accepted : test .ordinary 7229 0x276b80038fab74637b77bfe80eb63ad6f7dff5f7afbdf7febefb5defefefedf7d5d40768e83d6fabbd7d6beac76daf41db5b71d01e375beadbadf1bd8dedf57f7dff7f7feab6f1b5ef6f57fd6edebd6fb401f5a341f5137401d1efaffb7fdb5a27bfeffbfea375dd77beaffbfeffb7d5b80d8ebad01f7ddf51d89deefa8e8f1fffe3aeaff5feffffaffffbfffeffffbfffeab75bb47fffdbbafab46dedef5dde3eadd5ddb1bd777bef7d5a30004f07576beaed7a3fdff57bded5d1bd6d7db7db6b5b31 = true := by
  apply test_of_residual .ordinary 7229 0x276b80038fab74637b77bfe80eb63ad6f7dff5f7afbdf7febefb5defefefedf7d5d40768e83d6fabbd7d6beac76daf41db5b71d01e375beadbadf1bd8dedf57f7dff7f7feab6f1b5ef6f57fd6edebd6fb401f5a341f5137401d1efaffb7fdb5a27bfeffbfea375dd77beaffbfeffb7d5b80d8ebad01f7ddf51d89deefa8e8f1fffe3aeaff5feffffaffffbfffeffffbfffeab75bb47fffdbbafab46dedef5dde3eadd5ddb1bd777bef7d5a30004f07576beaed7a3fdff57bded5d1bd6d7db7db6b5b31
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [cutoff_exact]
    have h := residual_closed
    rw [initial] at h
    exact h

theorem closed : (searchMode 7229 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052Session026b.Row763
