import lemmas.E1052Session7a76.Row703.Segment00
import lemmas.E1052Session7a76.Row703.Segment01
import lemmas.E1052Session7a76.Row703.Segment02
import lemmas.E1052Session7a76.Row703.Segment03
import lemmas.E1052Session7a76.Row703.Segment04
import lemmas.E1052Session7a76.Row703.Segment05
import lemmas.E1052Session7a76.Row703.Segment06
import lemmas.E1052Session7a76.Row703.Segment07
import lemmas.E1052Session7a76.Row703.Segment08
import lemmas.E1052Session7a76.Row703.Segment09
import lemmas.E1052Session7a76.Row703.Segment10
import lemmas.E1052Session7a76.Row703.Segment11
import lemmas.E1052Session7a76.Row703.Segment12
import lemmas.E1052Session7a76.Row703.Segment13
import lemmas.E1052Session7a76.Row703.Segment14
import lemmas.E1052Session7a76.Row703.Segment15
import lemmas.E1052Session7a76.Row703.Segment16
import lemmas.E1052Session7a76.Row703.Segment17
import lemmas.E1052Session7a76.Row703.Segment18
import lemmas.E1052Session7a76.Row703.Segment19
import lemmas.E1052Session7a76.Row703.Segment20
import lemmas.E1052Session7a76.Row703.Segment21
import lemmas.E1052Session7a76.Row703.Segment22
import lemmas.E1052Session7a76.Row703.Segment23
import lemmas.E1052Session7a76.Row703.Segment24
import lemmas.E1052Session7a76.Row703.Segment25
import lemmas.E1052Session7a76.Row703.Segment26
import lemmas.E1052Session7a76.Row703.Segment27
import lemmas.E1052Session7a76.Row703.Segment28
import lemmas.E1052Session7a76.Row703.Segment29
import lemmas.E1052Session7a76.Row703.Segment30
import lemmas.E1052Session7a76.Row703.Segment31
import lemmas.E1052Session7a76.Row703.Segment32
import lemmas.E1052Session7a76.Row703.Segment33
import lemmas.E1052Session7a76.Row703.Segment34
import lemmas.E1052Session7a76.Row703.Segment35
import lemmas.E1052Session7a76.Row703.Segment36
import lemmas.E1052Session7a76.Row703.Segment37
import lemmas.E1052Session7a76.Row703.Segment38
import lemmas.E1052Session7a76.Row703.Segment39
import lemmas.E1052Session7a76.Row703.Segment40
import lemmas.E1052Session7a76.Row703.Segment41
import lemmas.E1052Session7a76.Row703.Segment42
import lemmas.E1052Session7a76.Row703.Segment43
import lemmas.E1052Session7a76.Row703.Segment44
import lemmas.E1052Session7a76.Row703.Segment45
import lemmas.E1052Session7a76.Row703.Segment46
import lemmas.E1052Session7a76.Row703.Segment47
import lemmas.E1052Session7a76.Row703.Segment48
import lemmas.E1052Session7a76.Row703.Segment49

/-!
Exact original H3 row703: ordinary, base18013, original position564.
Session: sess-20261214-0603-7a76.
Original search and certificates retain the credits in PureNumericDefault.
Exact residual composition and adapter: f2f3. Literal segmentation: session7a76.
Full cursor data is untrusted; every transition is proved by decide +kernel.
Implicit zero actions remain part of the original decoder semantics.
-/

namespace E1052Session7a76.Row703

open WitegForest WitegNumericInstructions WitegRejectedCover
open H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem residual_closed : rowResidual cursor00 = some 0 := by
  calc
    rowResidual cursor00 = rowResidual cursor01 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor00 cursor01 segment00
    _ = rowResidual cursor02 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor01 cursor02 segment01
    _ = rowResidual cursor03 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor02 cursor03 segment02
    _ = rowResidual cursor04 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor03 cursor04 segment03
    _ = rowResidual cursor05 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor04 cursor05 segment04
    _ = rowResidual cursor06 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor05 cursor06 segment05
    _ = rowResidual cursor07 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor06 cursor07 segment06
    _ = rowResidual cursor08 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor07 cursor08 segment07
    _ = rowResidual cursor09 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor08 cursor09 segment08
    _ = rowResidual cursor10 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor09 cursor10 segment09
    _ = rowResidual cursor11 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor10 cursor11 segment10
    _ = rowResidual cursor12 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor11 cursor12 segment11
    _ = rowResidual cursor13 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor12 cursor13 segment12
    _ = rowResidual cursor14 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor13 cursor14 segment13
    _ = rowResidual cursor15 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor14 cursor15 segment14
    _ = rowResidual cursor16 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor15 cursor16 segment15
    _ = rowResidual cursor17 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor16 cursor17 segment16
    _ = rowResidual cursor18 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor17 cursor18 segment17
    _ = rowResidual cursor19 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor18 cursor19 segment18
    _ = rowResidual cursor20 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor19 cursor20 segment19
    _ = rowResidual cursor21 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor20 cursor21 segment20
    _ = rowResidual cursor22 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor21 cursor22 segment21
    _ = rowResidual cursor23 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor22 cursor23 segment22
    _ = rowResidual cursor24 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor23 cursor24 segment23
    _ = rowResidual cursor25 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor24 cursor25 segment24
    _ = rowResidual cursor26 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor25 cursor26 segment25
    _ = rowResidual cursor27 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor26 cursor27 segment26
    _ = rowResidual cursor28 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor27 cursor28 segment27
    _ = rowResidual cursor29 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor28 cursor29 segment28
    _ = rowResidual cursor30 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor29 cursor30 segment29
    _ = rowResidual cursor31 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor30 cursor31 segment30
    _ = rowResidual cursor32 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor31 cursor32 segment31
    _ = rowResidual cursor33 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor32 cursor33 segment32
    _ = rowResidual cursor34 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor33 cursor34 segment33
    _ = rowResidual cursor35 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor34 cursor35 segment34
    _ = rowResidual cursor36 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor35 cursor36 segment35
    _ = rowResidual cursor37 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor36 cursor37 segment36
    _ = rowResidual cursor38 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor37 cursor38 segment37
    _ = rowResidual cursor39 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor38 cursor39 segment38
    _ = rowResidual cursor40 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor39 cursor40 segment39
    _ = rowResidual cursor41 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor40 cursor41 segment40
    _ = rowResidual cursor42 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor41 cursor42 segment41
    _ = rowResidual cursor43 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor42 cursor43 segment42
    _ = rowResidual cursor44 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor43 cursor44 segment43
    _ = rowResidual cursor45 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor44 cursor45 segment44
    _ = rowResidual cursor46 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor45 cursor46 segment45
    _ = rowResidual cursor47 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor46 cursor47 segment46
    _ = rowResidual cursor48 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor47 cursor48 segment47
    _ = rowResidual cursor49 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 16 cursor48 cursor49 segment48
    _ = rowResidual cursor50 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 18013 53 .ordinary
        9007199254740992 15 cursor49 cursor50 segment49
    _ = some 0 := rfl

theorem position : ordinaryRows[564]? = some 18013 ∧
    ordinaryCells[564]? = some 0x751ebabfc6eeff7eaf7f5000074600c76d7ad6eafa8fafffff51bad7f5a3eac76ddefabdd1dfbfab1ba003efb7dfaa0eeddb5bab5dbeb5bdfb576b006eaebed75d6fd7dbab6fb5db475b46dec07af5d6d1ebb76d7db76bfb5f7d1feffdadff6b6f5ddf7aeef007a3d7d1ebebeb5ff5beaefab41befa8081bfebfeb5f576b5b77bdef7b7bfd5a031f6fb6fab5b35 := by decide +kernel

theorem accepted : test .ordinary 18013 0x751ebabfc6eeff7eaf7f5000074600c76d7ad6eafa8fafffff51bad7f5a3eac76ddefabdd1dfbfab1ba003efb7dfaa0eeddb5bab5dbeb5bdfb576b006eaebed75d6fd7dbab6fb5db475b46dec07af5d6d1ebb76d7db76bfb5f7d1feffdadff6b6f5ddf7aeef007a3d7d1ebebeb5ff5beaefab41befa8081bfebfeb5f576b5b77bdef7b7bfd5a031f6fb6fab5b35 = true := by
  apply test_of_residual .ordinary 18013 0x751ebabfc6eeff7eaf7f5000074600c76d7ad6eafa8fafffff51bad7f5a3eac76ddefabdd1dfbfab1ba003efb7dfaa0eeddb5bab5dbeb5bdfb576b006eaebed75d6fd7dbab6fb5db475b46dec07af5d6d1ebb76d7db76bfb5f7d1feffdadff6b6f5ddf7aeef007a3d7d1ebebeb5ff5beaefab41befa8081bfebfeb5f576b5b77bdef7b7bfd5a031f6fb6fab5b35
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [cutoff_exact]
    have h := residual_closed
    rw [initial] at h
    exact h

theorem closed : (searchMode 18013 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052Session7a76.Row703
