import lemmas.E1052Session026b.Row698.Segment00
import lemmas.E1052Session026b.Row698.Segment01
import lemmas.E1052Session026b.Row698.Segment02
import lemmas.E1052Session026b.Row698.Segment03
import lemmas.E1052Session026b.Row698.Segment04
import lemmas.E1052Session026b.Row698.Segment05
import lemmas.E1052Session026b.Row698.Segment06
import lemmas.E1052Session026b.Row698.Segment07
import lemmas.E1052Session026b.Row698.Segment08
import lemmas.E1052Session026b.Row698.Segment09
import lemmas.E1052Session026b.Row698.Segment10
import lemmas.E1052Session026b.Row698.Segment11
import lemmas.E1052Session026b.Row698.Segment12
import lemmas.E1052Session026b.Row698.Segment13
import lemmas.E1052Session026b.Row698.Segment14
import lemmas.E1052Session026b.Row698.Segment15
import lemmas.E1052Session026b.Row698.Segment16
import lemmas.E1052Session026b.Row698.Segment17
import lemmas.E1052Session026b.Row698.Segment18
import lemmas.E1052Session026b.Row698.Segment19
import lemmas.E1052Session026b.Row698.Segment20
import lemmas.E1052Session026b.Row698.Segment21
import lemmas.E1052Session026b.Row698.Segment22
import lemmas.E1052Session026b.Row698.Segment23
import lemmas.E1052Session026b.Row698.Segment24

/-!
Exact original E1052 H3 manifest row698, ordinary14437, position429.
Session: sess-20261214-0607-026b.
The original numerical search/certificate retains the credits in
PureNumericDefault.  Residual composition and cached adapter are by f2f3.
Full-cursor segmentation method is by session7a76; exact row698 by session026b.
Generated data is untrusted; each transition is proved by decide +kernel.
-/

namespace E1052Session026b.Row698

open WitegForest WitegNumericInstructions WitegRejectedCover
open H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem residual_closed : rowResidual cursor00 = some 0 := by
  calc
    rowResidual cursor00 = rowResidual cursor01 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 14437 53 .ordinary
        288230376151711744 32 cursor00 cursor01 segment00
    _ = rowResidual cursor02 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 14437 53 .ordinary
        288230376151711744 32 cursor01 cursor02 segment01
    _ = rowResidual cursor03 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 14437 53 .ordinary
        288230376151711744 32 cursor02 cursor03 segment02
    _ = rowResidual cursor04 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 14437 53 .ordinary
        288230376151711744 32 cursor03 cursor04 segment03
    _ = rowResidual cursor05 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 14437 53 .ordinary
        288230376151711744 32 cursor04 cursor05 segment04
    _ = rowResidual cursor06 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 14437 53 .ordinary
        288230376151711744 32 cursor05 cursor06 segment05
    _ = rowResidual cursor07 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 14437 53 .ordinary
        288230376151711744 32 cursor06 cursor07 segment06
    _ = rowResidual cursor08 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 14437 53 .ordinary
        288230376151711744 32 cursor07 cursor08 segment07
    _ = rowResidual cursor09 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 14437 53 .ordinary
        288230376151711744 32 cursor08 cursor09 segment08
    _ = rowResidual cursor10 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 14437 53 .ordinary
        288230376151711744 32 cursor09 cursor10 segment09
    _ = rowResidual cursor11 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 14437 53 .ordinary
        288230376151711744 32 cursor10 cursor11 segment10
    _ = rowResidual cursor12 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 14437 53 .ordinary
        288230376151711744 32 cursor11 cursor12 segment11
    _ = rowResidual cursor13 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 14437 53 .ordinary
        288230376151711744 32 cursor12 cursor13 segment12
    _ = rowResidual cursor14 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 14437 53 .ordinary
        288230376151711744 32 cursor13 cursor14 segment13
    _ = rowResidual cursor15 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 14437 53 .ordinary
        288230376151711744 32 cursor14 cursor15 segment14
    _ = rowResidual cursor16 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 14437 53 .ordinary
        288230376151711744 32 cursor15 cursor16 segment15
    _ = rowResidual cursor17 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 14437 53 .ordinary
        288230376151711744 32 cursor16 cursor17 segment16
    _ = rowResidual cursor18 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 14437 53 .ordinary
        288230376151711744 32 cursor17 cursor18 segment17
    _ = rowResidual cursor19 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 14437 53 .ordinary
        288230376151711744 32 cursor18 cursor19 segment18
    _ = rowResidual cursor20 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 14437 53 .ordinary
        288230376151711744 32 cursor19 cursor20 segment19
    _ = rowResidual cursor21 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 14437 53 .ordinary
        288230376151711744 32 cursor20 cursor21 segment20
    _ = rowResidual cursor22 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 14437 53 .ordinary
        288230376151711744 32 cursor21 cursor22 segment21
    _ = rowResidual cursor23 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 14437 53 .ordinary
        288230376151711744 32 cursor22 cursor23 segment22
    _ = rowResidual cursor24 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 14437 53 .ordinary
        288230376151711744 32 cursor23 cursor24 segment23
    _ = rowResidual cursor25 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 14437 53 .ordinary
        288230376151711744 32 cursor24 cursor25 segment24
    _ = some 0 := rfl

theorem position : ordinaryRows[429]? = some 14437 ∧
    ordinaryCells[429]? = some 0x1edebeb0001e80e8ed75b5ff7fd4746dbbabdefabfeffbfeffad6869ba00035a00c75a306273fc75bdfadfeffffaffffb56eb01ed1e8e3da38eebfffedaeadda368ffffbfffeffffb7dd7d5a36f5efbd75d75ef5ef5debdf7bfec75efadb5ff6d6b77f7ddff7ab46f47df506ef477407b5d1f5ba86ebaed7adc1bafab83d75eb775dad6f7ddbab5b3a := by decide +kernel

theorem accepted : test .ordinary 14437 0x1edebeb0001e80e8ed75b5ff7fd4746dbbabdefabfeffbfeffad6869ba00035a00c75a306273fc75bdfadfeffffaffffb56eb01ed1e8e3da38eebfffedaeadda368ffffbfffeffffb7dd7d5a36f5efbd75d75ef5ef5debdf7bfec75efadb5ff6d6b77f7ddff7ab46f47df506ef477407b5d1f5ba86ebaed7adc1bafab83d75eb775dad6f7ddbab5b3a = true := by
  apply test_of_residual .ordinary 14437 0x1edebeb0001e80e8ed75b5ff7fd4746dbbabdefabfeffbfeffad6869ba00035a00c75a306273fc75bdfadfeffffaffffb56eb01ed1e8e3da38eebfffedaeadda368ffffbfffeffffb7dd7d5a36f5efbd75d75ef5ef5debdf7bfec75efadb5ff6d6b77f7ddff7ab46f47df506ef477407b5d1f5ba86ebaed7adc1bafab83d75eb775dad6f7ddbab5b3a
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [cutoff_exact]
    have h := residual_closed
    rw [initial] at h
    exact h

theorem closed : (searchMode 14437 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052Session026b.Row698
