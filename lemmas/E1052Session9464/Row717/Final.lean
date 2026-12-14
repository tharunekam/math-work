import lemmas.E1052Session9464.Row717.Segment00
import lemmas.E1052Session9464.Row717.Segment01
import lemmas.E1052Session9464.Row717.Segment02
import lemmas.E1052Session9464.Row717.Segment03
import lemmas.E1052Session9464.Row717.Segment04
import lemmas.E1052Session9464.Row717.Segment05
import lemmas.E1052Session9464.Row717.Segment06
import lemmas.E1052Session9464.Row717.Segment07
import lemmas.E1052Session9464.Row717.Segment08
import lemmas.E1052Session9464.Row717.Segment09
import lemmas.E1052Session9464.Row717.Segment10
import lemmas.E1052Session9464.Row717.Segment11
import lemmas.E1052Session9464.Row717.Segment12
import lemmas.E1052Session9464.Row717.Segment13
import lemmas.E1052Session9464.Row717.Segment14
import lemmas.E1052Session9464.Row717.Segment15
import lemmas.E1052Session9464.Row717.Segment16
import lemmas.E1052Session9464.Row717.Segment17
import lemmas.E1052Session9464.Row717.Segment18
import lemmas.E1052Session9464.Row717.Segment19
import lemmas.E1052Session9464.Row717.Segment20
import lemmas.E1052Session9464.Row717.Segment21
import lemmas.E1052Session9464.Row717.Segment22
import lemmas.E1052Session9464.Row717.Segment23
import lemmas.E1052Session9464.Row717.Segment24
import lemmas.E1052Session9464.Row717.Segment25
import lemmas.E1052Session9464.Row717.Segment26

/-!
Exact original E1052 H3 manifest row717, ordinary3041, position13.
Session: sess-20261214-0558-9464.
The original numerical search/certificate retains the credits in
PureNumericDefault.  Residual composition and cached adapter are by f2f3.
Complete-cursor segmentation method by session7a76; accepted Row656 tools by sessionb74a.
This exact row717 adaptation is by sess-20261214-0558-9464.
Generated data is untrusted; each transition is proved by decide +kernel.
-/

namespace E1052Session9464.Row717

open WitegForest WitegNumericInstructions WitegRejectedCover
open H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem residual_closed : rowResidual cursor00 = some 0 := by
  calc
    rowResidual cursor00 = rowResidual cursor01 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3041 53 .ordinary
        562949953421312 32 cursor00 cursor01 segment00
    _ = rowResidual cursor02 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3041 53 .ordinary
        562949953421312 32 cursor01 cursor02 segment01
    _ = rowResidual cursor03 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3041 53 .ordinary
        562949953421312 32 cursor02 cursor03 segment02
    _ = rowResidual cursor04 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3041 53 .ordinary
        562949953421312 32 cursor03 cursor04 segment03
    _ = rowResidual cursor05 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3041 53 .ordinary
        562949953421312 32 cursor04 cursor05 segment04
    _ = rowResidual cursor06 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3041 53 .ordinary
        562949953421312 32 cursor05 cursor06 segment05
    _ = rowResidual cursor07 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3041 53 .ordinary
        562949953421312 32 cursor06 cursor07 segment06
    _ = rowResidual cursor08 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3041 53 .ordinary
        562949953421312 32 cursor07 cursor08 segment07
    _ = rowResidual cursor09 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3041 53 .ordinary
        562949953421312 32 cursor08 cursor09 segment08
    _ = rowResidual cursor10 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3041 53 .ordinary
        562949953421312 32 cursor09 cursor10 segment09
    _ = rowResidual cursor11 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3041 53 .ordinary
        562949953421312 32 cursor10 cursor11 segment10
    _ = rowResidual cursor12 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3041 53 .ordinary
        562949953421312 32 cursor11 cursor12 segment11
    _ = rowResidual cursor13 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3041 53 .ordinary
        562949953421312 32 cursor12 cursor13 segment12
    _ = rowResidual cursor14 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3041 53 .ordinary
        562949953421312 32 cursor13 cursor14 segment13
    _ = rowResidual cursor15 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3041 53 .ordinary
        562949953421312 32 cursor14 cursor15 segment14
    _ = rowResidual cursor16 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3041 53 .ordinary
        562949953421312 32 cursor15 cursor16 segment15
    _ = rowResidual cursor17 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3041 53 .ordinary
        562949953421312 32 cursor16 cursor17 segment16
    _ = rowResidual cursor18 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3041 53 .ordinary
        562949953421312 32 cursor17 cursor18 segment17
    _ = rowResidual cursor19 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3041 53 .ordinary
        562949953421312 32 cursor18 cursor19 segment18
    _ = rowResidual cursor20 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3041 53 .ordinary
        562949953421312 32 cursor19 cursor20 segment19
    _ = rowResidual cursor21 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3041 53 .ordinary
        562949953421312 32 cursor20 cursor21 segment20
    _ = rowResidual cursor22 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3041 53 .ordinary
        562949953421312 32 cursor21 cursor22 segment21
    _ = rowResidual cursor23 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3041 53 .ordinary
        562949953421312 32 cursor22 cursor23 segment22
    _ = rowResidual cursor24 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3041 53 .ordinary
        562949953421312 32 cursor23 cursor24 segment23
    _ = rowResidual cursor25 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3041 53 .ordinary
        562949953421312 32 cursor24 cursor25 segment24
    _ = rowResidual cursor26 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3041 53 .ordinary
        562949953421312 32 cursor25 cursor26 segment25
    _ = rowResidual cursor27 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3041 53 .ordinary
        562949953421312 32 cursor26 cursor27 segment26
    _ = some 0 := rfl

theorem position : ordinaryRows[13]? = some 3041 ∧
    ordinaryCells[13]? = some 0x76b80eb57d6fa00fb5d60fab77d1db6badbea0fd7506e0ef51f46eb5baff56fa8ef7d5d6fa00ef5bc1f5bbe8375bb7d1dd76d75eefbef6fbd5ffff6f51dda7d5bdff76ff7fdf7fdfeaf7d6800ffb563ac6d00007d7df6f51d803abbaba3aed01d741d6ed77fabb01d5f6bebeadbedfeafbf7ffeffffdffffbffff6bfebabbb7dffff6bdf5ebdbbddef7d5a0ed7db6b5ff5b5ded31 := by decide +kernel

theorem accepted : test .ordinary 3041 0x76b80eb57d6fa00fb5d60fab77d1db6badbea0fd7506e0ef51f46eb5baff56fa8ef7d5d6fa00ef5bc1f5bbe8375bb7d1dd76d75eefbef6fbd5ffff6f51dda7d5bdff76ff7fdf7fdfeaf7d6800ffb563ac6d00007d7df6f51d803abbaba3aed01d741d6ed77fabb01d5f6bebeadbedfeafbf7ffeffffdffffbffff6bfebabbb7dffff6bdf5ebdbbddef7d5a0ed7db6b5ff5b5ded31 = true := by
  apply test_of_residual .ordinary 3041 0x76b80eb57d6fa00fb5d60fab77d1db6badbea0fd7506e0ef51f46eb5baff56fa8ef7d5d6fa00ef5bc1f5bbe8375bb7d1dd76d75eefbef6fbd5ffff6f51dda7d5bdff76ff7fdf7fdfeaf7d6800ffb563ac6d00007d7df6f51d803abbaba3aed01d741d6ed77fabb01d5f6bebeadbedfeafbf7ffeffffdffffbffff6bfebabbb7dffff6bdf5ebdbbddef7d5a0ed7db6b5ff5b5ded31
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [cutoff_exact]
    have h := residual_closed
    rw [initial] at h
    exact h

theorem closed : (searchMode 3041 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052Session9464.Row717
