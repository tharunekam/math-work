import lemmas.E1052Session941d.Row748.Segment00
import lemmas.E1052Session941d.Row748.Segment01
import lemmas.E1052Session941d.Row748.Segment02
import lemmas.E1052Session941d.Row748.Segment03
import lemmas.E1052Session941d.Row748.Segment04
import lemmas.E1052Session941d.Row748.Segment05
import lemmas.E1052Session941d.Row748.Segment06
import lemmas.E1052Session941d.Row748.Segment07
import lemmas.E1052Session941d.Row748.Segment08
import lemmas.E1052Session941d.Row748.Segment09
import lemmas.E1052Session941d.Row748.Segment10
import lemmas.E1052Session941d.Row748.Segment11
import lemmas.E1052Session941d.Row748.Segment12
import lemmas.E1052Session941d.Row748.Segment13
import lemmas.E1052Session941d.Row748.Segment14
import lemmas.E1052Session941d.Row748.Segment15
import lemmas.E1052Session941d.Row748.Segment16
import lemmas.E1052Session941d.Row748.Segment17
import lemmas.E1052Session941d.Row748.Segment18
import lemmas.E1052Session941d.Row748.Segment19
import lemmas.E1052Session941d.Row748.Segment20
import lemmas.E1052Session941d.Row748.Segment21
import lemmas.E1052Session941d.Row748.Segment22
import lemmas.E1052Session941d.Row748.Segment23
import lemmas.E1052Session941d.Row748.Segment24
import lemmas.E1052Session941d.Row748.Segment25
import lemmas.E1052Session941d.Row748.Segment26
import lemmas.E1052Session941d.Row748.Segment27
import lemmas.E1052Session941d.Row748.Segment28
import lemmas.E1052Session941d.Row748.Segment29
import lemmas.E1052Session941d.Row748.Segment30
import lemmas.E1052Session941d.Row748.Segment31
import lemmas.E1052Session941d.Row748.Segment32
import lemmas.E1052Session941d.Row748.Segment33
import lemmas.E1052Session941d.Row748.Segment34
import lemmas.E1052Session941d.Row748.Segment35
import lemmas.E1052Session941d.Row748.Segment36
import lemmas.E1052Session941d.Row748.Segment37
import lemmas.E1052Session941d.Row748.Segment38
import lemmas.E1052Session941d.Row748.Segment39
import lemmas.E1052Session941d.Row748.Segment40
import lemmas.E1052Session941d.Row748.Segment41
import lemmas.E1052Session941d.Row748.Segment42
import lemmas.E1052Session941d.Row748.Segment43
import lemmas.E1052Session941d.Row748.Segment44
import lemmas.E1052Session941d.Row748.Segment45
import lemmas.E1052Session941d.Row748.Segment46
import lemmas.E1052Session941d.Row748.Segment47
import lemmas.E1052Session941d.Row748.Segment48
import lemmas.E1052Session941d.Row748.Segment49
import lemmas.E1052Session941d.Row748.Segment50
import lemmas.E1052Session941d.Row748.Segment51
import lemmas.E1052Session941d.Row748.Segment52
import lemmas.E1052Session941d.Row748.Segment53
import lemmas.E1052Session941d.Row748.Segment54
import lemmas.E1052Session941d.Row748.Segment55
import lemmas.E1052Session941d.Row748.Segment56
import lemmas.E1052Session941d.Row748.Segment57
import lemmas.E1052Session941d.Row748.Segment58
import lemmas.E1052Session941d.Row748.Segment59
import lemmas.E1052Session941d.Row748.Segment60
import lemmas.E1052Session941d.Row748.Segment61
import lemmas.E1052Session941d.Row748.Segment62
import lemmas.E1052Session941d.Row748.Segment63
import lemmas.E1052Session941d.Row748.Segment64
import lemmas.E1052Session941d.Row748.Segment65
import lemmas.E1052Session941d.Row748.Segment66

/-!
Exact original E1052 H3 packet748, ordinary22369, table position747.
Session: sess-20261214-0559-941d.
Original numerical search/certificate credit is retained in PureNumericDefault.
Residual composition and cached adapter: f2f3.
Full-cursor segmentation method: session7a76's accepted Row607.
This row adaptation uses unchanged original arithmetic and certificates.
Generated data is untrusted; each transition is proved by decide +kernel.
-/

namespace E1052Session941d.Row748

open WitegForest WitegNumericInstructions WitegRejectedCover
open H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem residual_closed : rowResidual cursor00 = some 0 := by
  calc
    rowResidual cursor00 = rowResidual cursor01 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor00 cursor01 segment00
    _ = rowResidual cursor02 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor01 cursor02 segment01
    _ = rowResidual cursor03 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor02 cursor03 segment02
    _ = rowResidual cursor04 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor03 cursor04 segment03
    _ = rowResidual cursor05 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor04 cursor05 segment04
    _ = rowResidual cursor06 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor05 cursor06 segment05
    _ = rowResidual cursor07 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor06 cursor07 segment06
    _ = rowResidual cursor08 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor07 cursor08 segment07
    _ = rowResidual cursor09 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor08 cursor09 segment08
    _ = rowResidual cursor10 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor09 cursor10 segment09
    _ = rowResidual cursor11 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor10 cursor11 segment10
    _ = rowResidual cursor12 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor11 cursor12 segment11
    _ = rowResidual cursor13 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor12 cursor13 segment12
    _ = rowResidual cursor14 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor13 cursor14 segment13
    _ = rowResidual cursor15 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor14 cursor15 segment14
    _ = rowResidual cursor16 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor15 cursor16 segment15
    _ = rowResidual cursor17 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor16 cursor17 segment16
    _ = rowResidual cursor18 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor17 cursor18 segment17
    _ = rowResidual cursor19 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor18 cursor19 segment18
    _ = rowResidual cursor20 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor19 cursor20 segment19
    _ = rowResidual cursor21 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor20 cursor21 segment20
    _ = rowResidual cursor22 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor21 cursor22 segment21
    _ = rowResidual cursor23 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor22 cursor23 segment22
    _ = rowResidual cursor24 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor23 cursor24 segment23
    _ = rowResidual cursor25 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor24 cursor25 segment24
    _ = rowResidual cursor26 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor25 cursor26 segment25
    _ = rowResidual cursor27 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor26 cursor27 segment26
    _ = rowResidual cursor28 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor27 cursor28 segment27
    _ = rowResidual cursor29 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor28 cursor29 segment28
    _ = rowResidual cursor30 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor29 cursor30 segment29
    _ = rowResidual cursor31 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor30 cursor31 segment30
    _ = rowResidual cursor32 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor31 cursor32 segment31
    _ = rowResidual cursor33 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor32 cursor33 segment32
    _ = rowResidual cursor34 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor33 cursor34 segment33
    _ = rowResidual cursor35 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor34 cursor35 segment34
    _ = rowResidual cursor36 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor35 cursor36 segment35
    _ = rowResidual cursor37 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor36 cursor37 segment36
    _ = rowResidual cursor38 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor37 cursor38 segment37
    _ = rowResidual cursor39 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor38 cursor39 segment38
    _ = rowResidual cursor40 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor39 cursor40 segment39
    _ = rowResidual cursor41 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor40 cursor41 segment40
    _ = rowResidual cursor42 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor41 cursor42 segment41
    _ = rowResidual cursor43 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor42 cursor43 segment42
    _ = rowResidual cursor44 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor43 cursor44 segment43
    _ = rowResidual cursor45 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor44 cursor45 segment44
    _ = rowResidual cursor46 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor45 cursor46 segment45
    _ = rowResidual cursor47 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor46 cursor47 segment46
    _ = rowResidual cursor48 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor47 cursor48 segment47
    _ = rowResidual cursor49 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor48 cursor49 segment48
    _ = rowResidual cursor50 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor49 cursor50 segment49
    _ = rowResidual cursor51 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor50 cursor51 segment50
    _ = rowResidual cursor52 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor51 cursor52 segment51
    _ = rowResidual cursor53 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor52 cursor53 segment52
    _ = rowResidual cursor54 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor53 cursor54 segment53
    _ = rowResidual cursor55 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor54 cursor55 segment54
    _ = rowResidual cursor56 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor55 cursor56 segment55
    _ = rowResidual cursor57 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor56 cursor57 segment56
    _ = rowResidual cursor58 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor57 cursor58 segment57
    _ = rowResidual cursor59 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor58 cursor59 segment58
    _ = rowResidual cursor60 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor59 cursor60 segment59
    _ = rowResidual cursor61 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor60 cursor61 segment60
    _ = rowResidual cursor62 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor61 cursor62 segment61
    _ = rowResidual cursor63 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor62 cursor63 segment62
    _ = rowResidual cursor64 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor63 cursor64 segment63
    _ = rowResidual cursor65 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor64 cursor65 segment64
    _ = rowResidual cursor66 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor65 cursor66 segment65
    _ = rowResidual cursor67 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 22369 53 .ordinary
        4398046511104 16 cursor66 cursor67 segment66
    _ = some 0 := rfl

theorem position : ordinaryRows[747]? = some 22369 ∧
    ordinaryCells[747]? = some 0x1ec06eaebd7efdfa83dfa9dedeaeeb776b7d5add001faf7d5a6f68fbedeae89fbead269bda0f7ed7f56243b5bd53d3dfb5ffff56bbda0093d7f7f575e83efabadbf5ff6adbfeaeda03efb5ea3ada375776003bd41df6efabafabafa3ebb5da000febb5ed7aeea003fbfaebbaee8ff1fb75d7f7ffddd75fdeefabfaf5ff575f47d76bb5f5bdf6b77bea0f6faebfeb7fd6fdf56ff5a3dc7beebfeaef7f5fff6bfbfaeefbd777beffabdb77bdef7f6f7fab407475f6fb6fab5b2a := by decide +kernel

theorem accepted : test .ordinary 22369 0x1ec06eaebd7efdfa83dfa9dedeaeeb776b7d5add001faf7d5a6f68fbedeae89fbead269bda0f7ed7f56243b5bd53d3dfb5ffff56bbda0093d7f7f575e83efabadbf5ff6adbfeaeda03efb5ea3ada375776003bd41df6efabafabafa3ebb5da000febb5ed7aeea003fbfaebbaee8ff1fb75d7f7ffddd75fdeefabfaf5ff575f47d76bb5f5bdf6b77bea0f6faebfeb7fd6fdf56ff5a3dc7beebfeaef7f5fff6bfbfaeefbd777beffabdb77bdef7f6f7fab407475f6fb6fab5b2a = true := by
  apply test_of_residual .ordinary 22369 0x1ec06eaebd7efdfa83dfa9dedeaeeb776b7d5add001faf7d5a6f68fbedeae89fbead269bda0f7ed7f56243b5bd53d3dfb5ffff56bbda0093d7f7f575e83efabadbf5ff6adbfeaeda03efb5ea3ada375776003bd41df6efabafabafa3ebb5da000febb5ed7aeea003fbfaebbaee8ff1fb75d7f7ffddd75fdeefabfaf5ff575f47d76bb5f5bdf6b77bea0f6faebfeb7fd6fdf56ff5a3dc7beebfeaef7f5fff6bfbfaeefbd777beffabdb77bdef7f6f7fab407475f6fb6fab5b2a
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [cutoff_exact]
    have h := residual_closed
    rw [initial] at h
    exact h

theorem closed : (searchMode 22369 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052Session941d.Row748

/- Original literal theorem names; no new assumptions. -/
namespace E1052H3Ced9.Remaining.Ordinary22369

open WitegForest WitegNumericInstructions WitegRejectedCover

theorem position : ordinaryRows[747]? = some 22369 ∧
    ordinaryCells[747]? = some 0x1ec06eaebd7efdfa83dfa9dedeaeeb776b7d5add001faf7d5a6f68fbedeae89fbead269bda0f7ed7f56243b5bd53d3dfb5ffff56bbda0093d7f7f575e83efabadbf5ff6adbfeaeda03efb5ea3ada375776003bd41df6efabafabafa3ebb5da000febb5ed7aeea003fbfaebbaee8ff1fb75d7f7ffddd75fdeefabfaf5ff575f47d76bb5f5bdf6b77bea0f6faebfeb7fd6fdf56ff5a3dc7beebfeaef7f5fff6bfbfaeefbd777beffabdb77bdef7f6f7fab407475f6fb6fab5b2a :=
  E1052Session941d.Row748.position

theorem accepted : test .ordinary 22369 0x1ec06eaebd7efdfa83dfa9dedeaeeb776b7d5add001faf7d5a6f68fbedeae89fbead269bda0f7ed7f56243b5bd53d3dfb5ffff56bbda0093d7f7f575e83efabadbf5ff6adbfeaeda03efb5ea3ada375776003bd41df6efabafabafa3ebb5da000febb5ed7aeea003fbfaebbaee8ff1fb75d7f7ffddd75fdeefabfaf5ff575f47d76bb5f5bdf6b77bea0f6faebfeb7fd6fdf56ff5a3dc7beebfeaef7f5fff6bfbfaeefbd777beffabdb77bdef7f6f7fab407475f6fb6fab5b2a = true :=
  E1052Session941d.Row748.accepted

theorem closed : (searchMode 22369 53 .ordinary).unresolved = 0 :=
  E1052Session941d.Row748.closed

end E1052H3Ced9.Remaining.Ordinary22369
