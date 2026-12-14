import lemmas.E1052Session7a76.Row705.Segment00
import lemmas.E1052Session7a76.Row705.Segment01
import lemmas.E1052Session7a76.Row705.Segment02
import lemmas.E1052Session7a76.Row705.Segment03
import lemmas.E1052Session7a76.Row705.Segment04
import lemmas.E1052Session7a76.Row705.Segment05
import lemmas.E1052Session7a76.Row705.Segment06
import lemmas.E1052Session7a76.Row705.Segment07
import lemmas.E1052Session7a76.Row705.Segment08
import lemmas.E1052Session7a76.Row705.Segment09
import lemmas.E1052Session7a76.Row705.Segment10
import lemmas.E1052Session7a76.Row705.Segment11
import lemmas.E1052Session7a76.Row705.Segment12
import lemmas.E1052Session7a76.Row705.Segment13
import lemmas.E1052Session7a76.Row705.Segment14
import lemmas.E1052Session7a76.Row705.Segment15
import lemmas.E1052Session7a76.Row705.Segment16
import lemmas.E1052Session7a76.Row705.Segment17
import lemmas.E1052Session7a76.Row705.Segment18
import lemmas.E1052Session7a76.Row705.Segment19
import lemmas.E1052Session7a76.Row705.Segment20
import lemmas.E1052Session7a76.Row705.Segment21
import lemmas.E1052Session7a76.Row705.Segment22
import lemmas.E1052Session7a76.Row705.Segment23
import lemmas.E1052Session7a76.Row705.Segment24
import lemmas.E1052Session7a76.Row705.Segment25
import lemmas.E1052Session7a76.Row705.Segment26
import lemmas.E1052Session7a76.Row705.Segment27
import lemmas.E1052Session7a76.Row705.Segment28
import lemmas.E1052Session7a76.Row705.Segment29
import lemmas.E1052Session7a76.Row705.Segment30
import lemmas.E1052Session7a76.Row705.Segment31
import lemmas.E1052Session7a76.Row705.Segment32
import lemmas.E1052Session7a76.Row705.Segment33
import lemmas.E1052Session7a76.Row705.Segment34
import lemmas.E1052Session7a76.Row705.Segment35
import lemmas.E1052Session7a76.Row705.Segment36
import lemmas.E1052Session7a76.Row705.Segment37
import lemmas.E1052Session7a76.Row705.Segment38
import lemmas.E1052Session7a76.Row705.Segment39
import lemmas.E1052Session7a76.Row705.Segment40
import lemmas.E1052Session7a76.Row705.Segment41
import lemmas.E1052Session7a76.Row705.Segment42
import lemmas.E1052Session7a76.Row705.Segment43
import lemmas.E1052Session7a76.Row705.Segment44
import lemmas.E1052Session7a76.Row705.Segment45
import lemmas.E1052Session7a76.Row705.Segment46
import lemmas.E1052Session7a76.Row705.Segment47
import lemmas.E1052Session7a76.Row705.Segment48
import lemmas.E1052Session7a76.Row705.Segment49

/-!
Exact original H3 row705: ordinary, base21881, original position728.
Session: sess-20261214-0603-7a76.
Original search and certificates retain the credits in PureNumericDefault.
Exact residual composition and adapter: f2f3. Literal segmentation: session7a76.
Full cursor data is untrusted; every transition is proved by decide +kernel.
Implicit zero actions remain part of the original decoder semantics.
-/

namespace E1052Session7a76.Row705

open WitegForest WitegNumericInstructions WitegRejectedCover
open H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem residual_closed : rowResidual cursor00 = some 0 := by
  calc
    rowResidual cursor00 = rowResidual cursor01 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor00 cursor01 segment00
    _ = rowResidual cursor02 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor01 cursor02 segment01
    _ = rowResidual cursor03 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor02 cursor03 segment02
    _ = rowResidual cursor04 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor03 cursor04 segment03
    _ = rowResidual cursor05 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor04 cursor05 segment04
    _ = rowResidual cursor06 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor05 cursor06 segment05
    _ = rowResidual cursor07 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor06 cursor07 segment06
    _ = rowResidual cursor08 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor07 cursor08 segment07
    _ = rowResidual cursor09 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor08 cursor09 segment08
    _ = rowResidual cursor10 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor09 cursor10 segment09
    _ = rowResidual cursor11 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor10 cursor11 segment10
    _ = rowResidual cursor12 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor11 cursor12 segment11
    _ = rowResidual cursor13 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor12 cursor13 segment12
    _ = rowResidual cursor14 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor13 cursor14 segment13
    _ = rowResidual cursor15 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor14 cursor15 segment14
    _ = rowResidual cursor16 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor15 cursor16 segment15
    _ = rowResidual cursor17 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor16 cursor17 segment16
    _ = rowResidual cursor18 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor17 cursor18 segment17
    _ = rowResidual cursor19 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor18 cursor19 segment18
    _ = rowResidual cursor20 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor19 cursor20 segment19
    _ = rowResidual cursor21 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor20 cursor21 segment20
    _ = rowResidual cursor22 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor21 cursor22 segment21
    _ = rowResidual cursor23 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor22 cursor23 segment22
    _ = rowResidual cursor24 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor23 cursor24 segment23
    _ = rowResidual cursor25 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor24 cursor25 segment24
    _ = rowResidual cursor26 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor25 cursor26 segment25
    _ = rowResidual cursor27 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor26 cursor27 segment26
    _ = rowResidual cursor28 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor27 cursor28 segment27
    _ = rowResidual cursor29 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor28 cursor29 segment28
    _ = rowResidual cursor30 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor29 cursor30 segment29
    _ = rowResidual cursor31 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor30 cursor31 segment30
    _ = rowResidual cursor32 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor31 cursor32 segment31
    _ = rowResidual cursor33 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor32 cursor33 segment32
    _ = rowResidual cursor34 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor33 cursor34 segment33
    _ = rowResidual cursor35 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor34 cursor35 segment34
    _ = rowResidual cursor36 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor35 cursor36 segment35
    _ = rowResidual cursor37 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor36 cursor37 segment36
    _ = rowResidual cursor38 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor37 cursor38 segment37
    _ = rowResidual cursor39 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor38 cursor39 segment38
    _ = rowResidual cursor40 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor39 cursor40 segment39
    _ = rowResidual cursor41 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor40 cursor41 segment40
    _ = rowResidual cursor42 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor41 cursor42 segment41
    _ = rowResidual cursor43 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor42 cursor43 segment42
    _ = rowResidual cursor44 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor43 cursor44 segment43
    _ = rowResidual cursor45 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor44 cursor45 segment44
    _ = rowResidual cursor46 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor45 cursor46 segment45
    _ = rowResidual cursor47 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor46 cursor47 segment46
    _ = rowResidual cursor48 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor47 cursor48 segment47
    _ = rowResidual cursor49 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 16 cursor48 cursor49 segment48
    _ = rowResidual cursor50 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 21881 53 .ordinary
        4398046511104 13 cursor49 cursor50 segment49
    _ = some 0 := rfl

theorem position : ordinaryRows[728]? = some 21881 ∧
    ordinaryCells[728]? = some 0x3fb68e8f5eba89f5ebd7f57001d1d1daed7aeddd01f5750747476f5ded7aec1f568c7d7d5f7abadeefefbf7ef5beb7ff7f5fff6a00fed758c7abd751bebea3b5d77683ada3b400078ea37eafea301fefbfeffba8c75ebbdfab5dbb7eb1d75b6ef7f5fdbbc1f568fabbf6d0006375d600dd75bfabffefefffb6ef6edef7d5a3b68ebbebaed7dadaef6ded6eaeadd2a := by decide +kernel

theorem accepted : test .ordinary 21881 0x3fb68e8f5eba89f5ebd7f57001d1d1daed7aeddd01f5750747476f5ded7aec1f568c7d7d5f7abadeefefbf7ef5beb7ff7f5fff6a00fed758c7abd751bebea3b5d77683ada3b400078ea37eafea301fefbfeffba8c75ebbdfab5dbb7eb1d75b6ef7f5fdbbc1f568fabbf6d0006375d600dd75bfabffefefffb6ef6edef7d5a3b68ebbebaed7dadaef6ded6eaeadd2a = true := by
  apply test_of_residual .ordinary 21881 0x3fb68e8f5eba89f5ebd7f57001d1d1daed7aeddd01f5750747476f5ded7aec1f568c7d7d5f7abadeefefbf7ef5beb7ff7f5fff6a00fed758c7abd751bebea3b5d77683ada3b400078ea37eafea301fefbfeffba8c75ebbdfab5dbb7eb1d75b6ef7f5fdbbc1f568fabbf6d0006375d600dd75bfabffefefffb6ef6edef7d5a3b68ebbebaed7dadaef6ded6eaeadd2a
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [cutoff_exact]
    have h := residual_closed
    rw [initial] at h
    exact h

theorem closed : (searchMode 21881 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052Session7a76.Row705
