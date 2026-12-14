import lemmas.E1052SessionB74a.Row667.Segment00
import lemmas.E1052SessionB74a.Row667.Segment01
import lemmas.E1052SessionB74a.Row667.Segment02
import lemmas.E1052SessionB74a.Row667.Segment03
import lemmas.E1052SessionB74a.Row667.Segment04
import lemmas.E1052SessionB74a.Row667.Segment05
import lemmas.E1052SessionB74a.Row667.Segment06
import lemmas.E1052SessionB74a.Row667.Segment07
import lemmas.E1052SessionB74a.Row667.Segment08
import lemmas.E1052SessionB74a.Row667.Segment09
import lemmas.E1052SessionB74a.Row667.Segment10
import lemmas.E1052SessionB74a.Row667.Segment11
import lemmas.E1052SessionB74a.Row667.Segment12
import lemmas.E1052SessionB74a.Row667.Segment13
import lemmas.E1052SessionB74a.Row667.Segment14
import lemmas.E1052SessionB74a.Row667.Segment15
import lemmas.E1052SessionB74a.Row667.Segment16
import lemmas.E1052SessionB74a.Row667.Segment17
import lemmas.E1052SessionB74a.Row667.Segment18
import lemmas.E1052SessionB74a.Row667.Segment19
import lemmas.E1052SessionB74a.Row667.Segment20
import lemmas.E1052SessionB74a.Row667.Segment21

/-!
Exact original E1052 H3 manifest row667, ordinary23021, position770.
Session: sess-20261214-0559-b74a.
The original numerical search/certificate retains the credits in
PureNumericDefault.  Residual composition and cached adapter are by f2f3.
Literal segmentation and this row certificate are by sessionb74a; method by session7a76.
Generated data is untrusted; each transition is proved by decide +kernel.
-/

namespace E1052SessionB74a.Row667

open WitegForest WitegNumericInstructions WitegRejectedCover
open H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem residual_closed : rowResidual cursor00 = some 0 := by
  calc
    rowResidual cursor00 = rowResidual cursor01 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 23021 53 .ordinary
        1125899906842624 32 cursor00 cursor01 segment00
    _ = rowResidual cursor02 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 23021 53 .ordinary
        1125899906842624 32 cursor01 cursor02 segment01
    _ = rowResidual cursor03 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 23021 53 .ordinary
        1125899906842624 32 cursor02 cursor03 segment02
    _ = rowResidual cursor04 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 23021 53 .ordinary
        1125899906842624 32 cursor03 cursor04 segment03
    _ = rowResidual cursor05 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 23021 53 .ordinary
        1125899906842624 32 cursor04 cursor05 segment04
    _ = rowResidual cursor06 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 23021 53 .ordinary
        1125899906842624 32 cursor05 cursor06 segment05
    _ = rowResidual cursor07 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 23021 53 .ordinary
        1125899906842624 32 cursor06 cursor07 segment06
    _ = rowResidual cursor08 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 23021 53 .ordinary
        1125899906842624 32 cursor07 cursor08 segment07
    _ = rowResidual cursor09 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 23021 53 .ordinary
        1125899906842624 32 cursor08 cursor09 segment08
    _ = rowResidual cursor10 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 23021 53 .ordinary
        1125899906842624 32 cursor09 cursor10 segment09
    _ = rowResidual cursor11 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 23021 53 .ordinary
        1125899906842624 32 cursor10 cursor11 segment10
    _ = rowResidual cursor12 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 23021 53 .ordinary
        1125899906842624 32 cursor11 cursor12 segment11
    _ = rowResidual cursor13 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 23021 53 .ordinary
        1125899906842624 32 cursor12 cursor13 segment12
    _ = rowResidual cursor14 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 23021 53 .ordinary
        1125899906842624 32 cursor13 cursor14 segment13
    _ = rowResidual cursor15 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 23021 53 .ordinary
        1125899906842624 32 cursor14 cursor15 segment14
    _ = rowResidual cursor16 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 23021 53 .ordinary
        1125899906842624 32 cursor15 cursor16 segment15
    _ = rowResidual cursor17 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 23021 53 .ordinary
        1125899906842624 32 cursor16 cursor17 segment16
    _ = rowResidual cursor18 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 23021 53 .ordinary
        1125899906842624 32 cursor17 cursor18 segment17
    _ = rowResidual cursor19 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 23021 53 .ordinary
        1125899906842624 32 cursor18 cursor19 segment18
    _ = rowResidual cursor20 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 23021 53 .ordinary
        1125899906842624 32 cursor19 cursor20 segment19
    _ = rowResidual cursor21 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 23021 53 .ordinary
        1125899906842624 32 cursor20 cursor21 segment20
    _ = rowResidual cursor22 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 23021 53 .ordinary
        1125899906842624 32 cursor21 cursor22 segment21
    _ = some 0 := rfl

theorem position : ordinaryRows[770]? = some 23021 ∧
    ordinaryCells[770]? = some 0xfeda00f5fbf57ef57f7ab7fd5fafeae03feb77d134ebdaffbfffeabb6bb7fd6dbdfbfbffefebffed407df576b6dd75d6bab6dd7768eb68c07db68f5fadb6fd6fadbead3adeb471dd5aeff56bb76ed6edbefebfb7783affabdfb68360ebd06f5fd5fff7ffedbeddbdefab476d01bef6d75f6c7b5d6eaeadd32 := by decide +kernel

theorem accepted : test .ordinary 23021 0xfeda00f5fbf57ef57f7ab7fd5fafeae03feb77d134ebdaffbfffeabb6bb7fd6dbdfbfbffefebffed407df576b6dd75d6bab6dd7768eb68c07db68f5fadb6fd6fadbead3adeb471dd5aeff56bb76ed6edbefebfb7783affabdfb68360ebd06f5fd5fff7ffedbeddbdefab476d01bef6d75f6c7b5d6eaeadd32 = true := by
  apply test_of_residual .ordinary 23021 0xfeda00f5fbf57ef57f7ab7fd5fafeae03feb77d134ebdaffbfffeabb6bb7fd6dbdfbfbffefebffed407df576b6dd75d6bab6dd7768eb68c07db68f5fadb6fd6fadbead3adeb471dd5aeff56bb76ed6edbefebfb7783affabdfb68360ebd06f5fd5fff7ffedbeddbdefab476d01bef6d75f6c7b5d6eaeadd32
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [cutoff_exact]
    have h := residual_closed
    rw [initial] at h
    exact h

theorem closed : (searchMode 23021 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052SessionB74a.Row667
