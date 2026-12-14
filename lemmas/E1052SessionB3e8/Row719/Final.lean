import lemmas.E1052SessionB3e8.Row719.Segment00
import lemmas.E1052SessionB3e8.Row719.Segment01
import lemmas.E1052SessionB3e8.Row719.Segment02
import lemmas.E1052SessionB3e8.Row719.Segment03
import lemmas.E1052SessionB3e8.Row719.Segment04
import lemmas.E1052SessionB3e8.Row719.Segment05
import lemmas.E1052SessionB3e8.Row719.Segment06
import lemmas.E1052SessionB3e8.Row719.Segment07
import lemmas.E1052SessionB3e8.Row719.Segment08
import lemmas.E1052SessionB3e8.Row719.Segment09
import lemmas.E1052SessionB3e8.Row719.Segment10
import lemmas.E1052SessionB3e8.Row719.Segment11
import lemmas.E1052SessionB3e8.Row719.Segment12
import lemmas.E1052SessionB3e8.Row719.Segment13
import lemmas.E1052SessionB3e8.Row719.Segment14
import lemmas.E1052SessionB3e8.Row719.Segment15
import lemmas.E1052SessionB3e8.Row719.Segment16
import lemmas.E1052SessionB3e8.Row719.Segment17
import lemmas.E1052SessionB3e8.Row719.Segment18
import lemmas.E1052SessionB3e8.Row719.Segment19
import lemmas.E1052SessionB3e8.Row719.Segment20
import lemmas.E1052SessionB3e8.Row719.Segment21
import lemmas.E1052SessionB3e8.Row719.Segment22
import lemmas.E1052SessionB3e8.Row719.Segment23
import lemmas.E1052SessionB3e8.Row719.Segment24
import lemmas.E1052SessionB3e8.Row719.Segment25
import lemmas.E1052SessionB3e8.Row719.Segment26
import lemmas.E1052SessionB3e8.Row719.Segment27

/-!
Exact original E1052 H3 manifest row719, ordinary7717, position171.
Session: sess-20261214-0606-b3e8.
The original numerical search/certificate retains the credits in
PureNumericDefault.  Residual composition and cached adapter are by f2f3.
Original full-cursor generator: session7a76. Row719 adaptation: sessionb3e8.
Generated data is untrusted; each transition is proved by decide +kernel.
-/

namespace E1052SessionB3e8.Row719

open WitegForest WitegNumericInstructions WitegRejectedCover
open H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem residual_closed : rowResidual cursor00 = some 0 := by
  calc
    rowResidual cursor00 = rowResidual cursor01 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7717 53 .ordinary
        9007199254740992 32 cursor00 cursor01 segment00
    _ = rowResidual cursor02 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7717 53 .ordinary
        9007199254740992 32 cursor01 cursor02 segment01
    _ = rowResidual cursor03 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7717 53 .ordinary
        9007199254740992 32 cursor02 cursor03 segment02
    _ = rowResidual cursor04 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7717 53 .ordinary
        9007199254740992 32 cursor03 cursor04 segment03
    _ = rowResidual cursor05 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7717 53 .ordinary
        9007199254740992 32 cursor04 cursor05 segment04
    _ = rowResidual cursor06 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7717 53 .ordinary
        9007199254740992 32 cursor05 cursor06 segment05
    _ = rowResidual cursor07 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7717 53 .ordinary
        9007199254740992 32 cursor06 cursor07 segment06
    _ = rowResidual cursor08 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7717 53 .ordinary
        9007199254740992 32 cursor07 cursor08 segment07
    _ = rowResidual cursor09 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7717 53 .ordinary
        9007199254740992 32 cursor08 cursor09 segment08
    _ = rowResidual cursor10 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7717 53 .ordinary
        9007199254740992 32 cursor09 cursor10 segment09
    _ = rowResidual cursor11 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7717 53 .ordinary
        9007199254740992 32 cursor10 cursor11 segment10
    _ = rowResidual cursor12 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7717 53 .ordinary
        9007199254740992 32 cursor11 cursor12 segment11
    _ = rowResidual cursor13 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7717 53 .ordinary
        9007199254740992 32 cursor12 cursor13 segment12
    _ = rowResidual cursor14 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7717 53 .ordinary
        9007199254740992 32 cursor13 cursor14 segment13
    _ = rowResidual cursor15 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7717 53 .ordinary
        9007199254740992 32 cursor14 cursor15 segment14
    _ = rowResidual cursor16 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7717 53 .ordinary
        9007199254740992 32 cursor15 cursor16 segment15
    _ = rowResidual cursor17 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7717 53 .ordinary
        9007199254740992 32 cursor16 cursor17 segment16
    _ = rowResidual cursor18 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7717 53 .ordinary
        9007199254740992 32 cursor17 cursor18 segment17
    _ = rowResidual cursor19 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7717 53 .ordinary
        9007199254740992 32 cursor18 cursor19 segment18
    _ = rowResidual cursor20 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7717 53 .ordinary
        9007199254740992 32 cursor19 cursor20 segment19
    _ = rowResidual cursor21 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7717 53 .ordinary
        9007199254740992 32 cursor20 cursor21 segment20
    _ = rowResidual cursor22 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7717 53 .ordinary
        9007199254740992 32 cursor21 cursor22 segment21
    _ = rowResidual cursor23 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7717 53 .ordinary
        9007199254740992 32 cursor22 cursor23 segment22
    _ = rowResidual cursor24 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7717 53 .ordinary
        9007199254740992 32 cursor23 cursor24 segment23
    _ = rowResidual cursor25 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7717 53 .ordinary
        9007199254740992 32 cursor24 cursor25 segment24
    _ = rowResidual cursor26 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7717 53 .ordinary
        9007199254740992 32 cursor25 cursor26 segment25
    _ = rowResidual cursor27 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7717 53 .ordinary
        9007199254740992 32 cursor26 cursor27 segment26
    _ = rowResidual cursor28 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 7717 53 .ordinary
        9007199254740992 32 cursor27 cursor28 segment27
    _ = some 0 := rfl

theorem position : ordinaryRows[171]? = some 7717 ∧
    ordinaryCells[171]? = some 0xf01d777df7d47b7d776bea0ebd1d71d776eff575dbeffba83eed7fdff7fdabfffeffffab6fabb5f576800ed63b5bb0001d01d1d70001c04eeffff8ebfff8efffeffffaffffbfffeffffbfffeffffb5fdfd5f6b00000000000000768ebac0000000740004ed4f5b6ebb740004ed6dbae813ff813f77cffff57fffffffdffffffff7fffffffdab77a8fab7b7bd777bef7d5a37db6b5b35 := by decide +kernel

theorem accepted : test .ordinary 7717 0xf01d777df7d47b7d776bea0ebd1d71d776eff575dbeffba83eed7fdff7fdabfffeffffab6fabb5f576800ed63b5bb0001d01d1d70001c04eeffff8ebfff8efffeffffaffffbfffeffffbfffeffffb5fdfd5f6b00000000000000768ebac0000000740004ed4f5b6ebb740004ed6dbae813ff813f77cffff57fffffffdffffffff7fffffffdab77a8fab7b7bd777bef7d5a37db6b5b35 = true := by
  apply test_of_residual .ordinary 7717 0xf01d777df7d47b7d776bea0ebd1d71d776eff575dbeffba83eed7fdff7fdabfffeffffab6fabb5f576800ed63b5bb0001d01d1d70001c04eeffff8ebfff8efffeffffaffffbfffeffffbfffeffffb5fdfd5f6b00000000000000768ebac0000000740004ed4f5b6ebb740004ed6dbae813ff813f77cffff57fffffffdffffffff7fffffffdab77a8fab7b7bd777bef7d5a37db6b5b35
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [cutoff_exact]
    have h := residual_closed
    rw [initial] at h
    exact h

theorem closed : (searchMode 7717 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052SessionB3e8.Row719
