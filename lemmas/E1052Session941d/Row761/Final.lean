import lemmas.E1052Session941d.Row761.Segment00
import lemmas.E1052Session941d.Row761.Segment01
import lemmas.E1052Session941d.Row761.Segment02
import lemmas.E1052Session941d.Row761.Segment03
import lemmas.E1052Session941d.Row761.Segment04
import lemmas.E1052Session941d.Row761.Segment05
import lemmas.E1052Session941d.Row761.Segment06
import lemmas.E1052Session941d.Row761.Segment07
import lemmas.E1052Session941d.Row761.Segment08
import lemmas.E1052Session941d.Row761.Segment09
import lemmas.E1052Session941d.Row761.Segment10
import lemmas.E1052Session941d.Row761.Segment11
import lemmas.E1052Session941d.Row761.Segment12
import lemmas.E1052Session941d.Row761.Segment13
import lemmas.E1052Session941d.Row761.Segment14
import lemmas.E1052Session941d.Row761.Segment15
import lemmas.E1052Session941d.Row761.Segment16
import lemmas.E1052Session941d.Row761.Segment17
import lemmas.E1052Session941d.Row761.Segment18
import lemmas.E1052Session941d.Row761.Segment19
import lemmas.E1052Session941d.Row761.Segment20
import lemmas.E1052Session941d.Row761.Segment21
import lemmas.E1052Session941d.Row761.Segment22
import lemmas.E1052Session941d.Row761.Segment23
import lemmas.E1052Session941d.Row761.Segment24
import lemmas.E1052Session941d.Row761.Segment25
import lemmas.E1052Session941d.Row761.Segment26
import lemmas.E1052Session941d.Row761.Segment27
import lemmas.E1052Session941d.Row761.Segment28
import lemmas.E1052Session941d.Row761.Segment29
import lemmas.E1052Session941d.Row761.Segment30
import lemmas.E1052Session941d.Row761.Segment31
import lemmas.E1052Session941d.Row761.Segment32
import lemmas.E1052Session941d.Row761.Segment33
import lemmas.E1052Session941d.Row761.Segment34
import lemmas.E1052Session941d.Row761.Segment35
import lemmas.E1052Session941d.Row761.Segment36
import lemmas.E1052Session941d.Row761.Segment37
import lemmas.E1052Session941d.Row761.Segment38
import lemmas.E1052Session941d.Row761.Segment39
import lemmas.E1052Session941d.Row761.Segment40
import lemmas.E1052Session941d.Row761.Segment41
import lemmas.E1052Session941d.Row761.Segment42
import lemmas.E1052Session941d.Row761.Segment43
import lemmas.E1052Session941d.Row761.Segment44
import lemmas.E1052Session941d.Row761.Segment45
import lemmas.E1052Session941d.Row761.Segment46
import lemmas.E1052Session941d.Row761.Segment47
import lemmas.E1052Session941d.Row761.Segment48
import lemmas.E1052Session941d.Row761.Segment49
import lemmas.E1052Session941d.Row761.Segment50
import lemmas.E1052Session941d.Row761.Segment51
import lemmas.E1052Session941d.Row761.Segment52
import lemmas.E1052Session941d.Row761.Segment53
import lemmas.E1052Session941d.Row761.Segment54
import lemmas.E1052Session941d.Row761.Segment55
import lemmas.E1052Session941d.Row761.Segment56
import lemmas.E1052Session941d.Row761.Segment57
import lemmas.E1052Session941d.Row761.Segment58
import lemmas.E1052Session941d.Row761.Segment59
import lemmas.E1052Session941d.Row761.Segment60
import lemmas.E1052Session941d.Row761.Segment61
import lemmas.E1052Session941d.Row761.Segment62
import lemmas.E1052Session941d.Row761.Segment63
import lemmas.E1052Session941d.Row761.Segment64
import lemmas.E1052Session941d.Row761.Segment65
import lemmas.E1052Session941d.Row761.Segment66
import lemmas.E1052Session941d.Row761.Segment67
import lemmas.E1052Session941d.Row761.Segment68
import lemmas.E1052Session941d.Row761.Segment69
import lemmas.E1052Session941d.Row761.Segment70

/-!
Exact original E1052 H3 packet761, ordinary11689, table position315.
Session: sess-20261214-0559-941d.
Original numerical search/certificate credit is retained in PureNumericDefault.
Residual composition and cached adapter: f2f3.
Full-cursor segmentation method: session7a76's accepted Row607.
This row adaptation uses unchanged original arithmetic and certificates.
Generated data is untrusted; each transition is proved by decide +kernel.
-/

namespace E1052Session941d.Row761

open WitegForest WitegNumericInstructions WitegRejectedCover
open H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem residual_closed : rowResidual cursor00 = some 0 := by
  calc
    rowResidual cursor00 = rowResidual cursor01 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor00 cursor01 segment00
    _ = rowResidual cursor02 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor01 cursor02 segment01
    _ = rowResidual cursor03 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor02 cursor03 segment02
    _ = rowResidual cursor04 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor03 cursor04 segment03
    _ = rowResidual cursor05 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor04 cursor05 segment04
    _ = rowResidual cursor06 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor05 cursor06 segment05
    _ = rowResidual cursor07 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor06 cursor07 segment06
    _ = rowResidual cursor08 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor07 cursor08 segment07
    _ = rowResidual cursor09 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor08 cursor09 segment08
    _ = rowResidual cursor10 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor09 cursor10 segment09
    _ = rowResidual cursor11 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor10 cursor11 segment10
    _ = rowResidual cursor12 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor11 cursor12 segment11
    _ = rowResidual cursor13 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor12 cursor13 segment12
    _ = rowResidual cursor14 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor13 cursor14 segment13
    _ = rowResidual cursor15 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor14 cursor15 segment14
    _ = rowResidual cursor16 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor15 cursor16 segment15
    _ = rowResidual cursor17 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor16 cursor17 segment16
    _ = rowResidual cursor18 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor17 cursor18 segment17
    _ = rowResidual cursor19 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor18 cursor19 segment18
    _ = rowResidual cursor20 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor19 cursor20 segment19
    _ = rowResidual cursor21 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor20 cursor21 segment20
    _ = rowResidual cursor22 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor21 cursor22 segment21
    _ = rowResidual cursor23 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor22 cursor23 segment22
    _ = rowResidual cursor24 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor23 cursor24 segment23
    _ = rowResidual cursor25 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor24 cursor25 segment24
    _ = rowResidual cursor26 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor25 cursor26 segment25
    _ = rowResidual cursor27 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor26 cursor27 segment26
    _ = rowResidual cursor28 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor27 cursor28 segment27
    _ = rowResidual cursor29 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor28 cursor29 segment28
    _ = rowResidual cursor30 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor29 cursor30 segment29
    _ = rowResidual cursor31 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor30 cursor31 segment30
    _ = rowResidual cursor32 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor31 cursor32 segment31
    _ = rowResidual cursor33 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor32 cursor33 segment32
    _ = rowResidual cursor34 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor33 cursor34 segment33
    _ = rowResidual cursor35 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor34 cursor35 segment34
    _ = rowResidual cursor36 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor35 cursor36 segment35
    _ = rowResidual cursor37 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor36 cursor37 segment36
    _ = rowResidual cursor38 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor37 cursor38 segment37
    _ = rowResidual cursor39 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor38 cursor39 segment38
    _ = rowResidual cursor40 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor39 cursor40 segment39
    _ = rowResidual cursor41 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor40 cursor41 segment40
    _ = rowResidual cursor42 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor41 cursor42 segment41
    _ = rowResidual cursor43 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor42 cursor43 segment42
    _ = rowResidual cursor44 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor43 cursor44 segment43
    _ = rowResidual cursor45 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor44 cursor45 segment44
    _ = rowResidual cursor46 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor45 cursor46 segment45
    _ = rowResidual cursor47 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor46 cursor47 segment46
    _ = rowResidual cursor48 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor47 cursor48 segment47
    _ = rowResidual cursor49 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor48 cursor49 segment48
    _ = rowResidual cursor50 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor49 cursor50 segment49
    _ = rowResidual cursor51 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor50 cursor51 segment50
    _ = rowResidual cursor52 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor51 cursor52 segment51
    _ = rowResidual cursor53 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor52 cursor53 segment52
    _ = rowResidual cursor54 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor53 cursor54 segment53
    _ = rowResidual cursor55 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor54 cursor55 segment54
    _ = rowResidual cursor56 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor55 cursor56 segment55
    _ = rowResidual cursor57 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor56 cursor57 segment56
    _ = rowResidual cursor58 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor57 cursor58 segment57
    _ = rowResidual cursor59 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor58 cursor59 segment58
    _ = rowResidual cursor60 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor59 cursor60 segment59
    _ = rowResidual cursor61 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor60 cursor61 segment60
    _ = rowResidual cursor62 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor61 cursor62 segment61
    _ = rowResidual cursor63 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor62 cursor63 segment62
    _ = rowResidual cursor64 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor63 cursor64 segment63
    _ = rowResidual cursor65 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor64 cursor65 segment64
    _ = rowResidual cursor66 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor65 cursor66 segment65
    _ = rowResidual cursor67 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor66 cursor67 segment66
    _ = rowResidual cursor68 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor67 cursor68 segment67
    _ = rowResidual cursor69 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor68 cursor69 segment68
    _ = rowResidual cursor70 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor69 cursor70 segment69
    _ = rowResidual cursor71 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 11689 53 .ordinary
        562949953421312 16 cursor70 cursor71 segment70
    _ = some 0 := rfl

theorem position : ordinaryRows[315]? = some 11689 ∧
    ordinaryCells[315]? = some 0xfffadbffb776af7ff7ff7ff7ff56f5ffdfff7f7f56ebd7b47bd6000003d680df756f41f54ed77b5d6fbfbfea3ebef7d5ff7fd756878f5da3a09d75b0746ebbbdadebdb6f8275d6b6defdbbd6b7ddefdbb7fb7faffffbfffeab758ed01d18fafc1daebaf6fafbd5fdfd7f6ac75ef7a8ffffb776bead1b49f4778eefafbd5fdfd7f6addeaeb71f5baff5efaead7d5d7ef7a0301b8eebb56dba3abb5d7af7aeeb6f5eddfdfeff7bdf7fb04ffffad75af5beb7bfef7fdbfef5683da031ed6fbedbab5b31 := by decide +kernel

theorem accepted : test .ordinary 11689 0xfffadbffb776af7ff7ff7ff7ff56f5ffdfff7f7f56ebd7b47bd6000003d680df756f41f54ed77b5d6fbfbfea3ebef7d5ff7fd756878f5da3a09d75b0746ebbbdadebdb6f8275d6b6defdbbd6b7ddefdbb7fb7faffffbfffeab758ed01d18fafc1daebaf6fafbd5fdfd7f6ac75ef7a8ffffb776bead1b49f4778eefafbd5fdfd7f6addeaeb71f5baff5efaead7d5d7ef7a0301b8eebb56dba3abb5d7af7aeeb6f5eddfdfeff7bdf7fb04ffffad75af5beb7bfef7fdbfef5683da031ed6fbedbab5b31 = true := by
  apply test_of_residual .ordinary 11689 0xfffadbffb776af7ff7ff7ff7ff56f5ffdfff7f7f56ebd7b47bd6000003d680df756f41f54ed77b5d6fbfbfea3ebef7d5ff7fd756878f5da3a09d75b0746ebbbdadebdb6f8275d6b6defdbbd6b7ddefdbb7fb7faffffbfffeab758ed01d18fafc1daebaf6fafbd5fdfd7f6ac75ef7a8ffffb776bead1b49f4778eefafbd5fdfd7f6addeaeb71f5baff5efaead7d5d7ef7a0301b8eebb56dba3abb5d7af7aeeb6f5eddfdfeff7bdf7fb04ffffad75af5beb7bfef7fdbfef5683da031ed6fbedbab5b31
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [cutoff_exact]
    have h := residual_closed
    rw [initial] at h
    exact h

theorem closed : (searchMode 11689 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052Session941d.Row761

/- Original literal theorem names; no new assumptions. -/
namespace E1052H3Ced9.Remaining.Ordinary11689

open WitegForest WitegNumericInstructions WitegRejectedCover

theorem position : ordinaryRows[315]? = some 11689 ∧
    ordinaryCells[315]? = some 0xfffadbffb776af7ff7ff7ff7ff56f5ffdfff7f7f56ebd7b47bd6000003d680df756f41f54ed77b5d6fbfbfea3ebef7d5ff7fd756878f5da3a09d75b0746ebbbdadebdb6f8275d6b6defdbbd6b7ddefdbb7fb7faffffbfffeab758ed01d18fafc1daebaf6fafbd5fdfd7f6ac75ef7a8ffffb776bead1b49f4778eefafbd5fdfd7f6addeaeb71f5baff5efaead7d5d7ef7a0301b8eebb56dba3abb5d7af7aeeb6f5eddfdfeff7bdf7fb04ffffad75af5beb7bfef7fdbfef5683da031ed6fbedbab5b31 :=
  E1052Session941d.Row761.position

theorem accepted : test .ordinary 11689 0xfffadbffb776af7ff7ff7ff7ff56f5ffdfff7f7f56ebd7b47bd6000003d680df756f41f54ed77b5d6fbfbfea3ebef7d5ff7fd756878f5da3a09d75b0746ebbbdadebdb6f8275d6b6defdbbd6b7ddefdbb7fb7faffffbfffeab758ed01d18fafc1daebaf6fafbd5fdfd7f6ac75ef7a8ffffb776bead1b49f4778eefafbd5fdfd7f6addeaeb71f5baff5efaead7d5d7ef7a0301b8eebb56dba3abb5d7af7aeeb6f5eddfdfeff7bdf7fb04ffffad75af5beb7bfef7fdbfef5683da031ed6fbedbab5b31 = true :=
  E1052Session941d.Row761.accepted

theorem closed : (searchMode 11689 53 .ordinary).unresolved = 0 :=
  E1052Session941d.Row761.closed

end E1052H3Ced9.Remaining.Ordinary11689
