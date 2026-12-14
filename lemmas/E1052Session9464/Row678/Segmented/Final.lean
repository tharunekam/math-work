import E1052Session9464.Row678.Segmented.Segment000
import E1052Session9464.Row678.Segmented.Segment001
import E1052Session9464.Row678.Segmented.Segment002
import E1052Session9464.Row678.Segmented.Segment003
import E1052Session9464.Row678.Segmented.Segment004
import E1052Session9464.Row678.Segmented.Segment005
import E1052Session9464.Row678.Segmented.Segment006
import E1052Session9464.Row678.Segmented.Segment007
import E1052Session9464.Row678.Segmented.Segment008
import E1052Session9464.Row678.Segmented.Segment009
import E1052Session9464.Row678.Segmented.Segment010
import E1052Session9464.Row678.Segmented.Segment011
import E1052Session9464.Row678.Segmented.Segment012
import E1052Session9464.Row678.Segmented.Segment013
import E1052Session9464.Row678.Segmented.Segment014
import E1052Session9464.Row678.Segmented.Segment015
import E1052Session9464.Row678.Segmented.Segment016
import E1052Session9464.Row678.Segmented.Segment017
import E1052Session9464.Row678.Segmented.Segment018
import E1052Session9464.Row678.Segmented.Segment019
import E1052Session9464.Row678.Segmented.Segment020
import E1052Session9464.Row678.Segmented.Segment021
import E1052Session9464.Row678.Segmented.Segment022

/-!
Exact original H3 row678: sixHoles3593, original table position8.
Session: sess-20261214-0558-9464.
Original verifier and certificates retain their inherited authorship.
Residual composition and cached adapter: f2f3.
Full-cursor generator/emitter template: session7a76's accepted row607.
Witness data is untrusted; every transition requires decide +kernel.
-/

namespace E1052Session9464.Row678.Segmented

open WitegForest WitegNumericInstructions WitegRejectedCover
open H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem residual_closed : rowResidual cursor000 = some 0 := by
  calc
    rowResidual cursor000 = rowResidual cursor001 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3593 53 .sixHoles
        144115188075855872 32 cursor000 cursor001 segment000
    _ = rowResidual cursor002 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3593 53 .sixHoles
        144115188075855872 32 cursor001 cursor002 segment001
    _ = rowResidual cursor003 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3593 53 .sixHoles
        144115188075855872 32 cursor002 cursor003 segment002
    _ = rowResidual cursor004 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3593 53 .sixHoles
        144115188075855872 32 cursor003 cursor004 segment003
    _ = rowResidual cursor005 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3593 53 .sixHoles
        144115188075855872 32 cursor004 cursor005 segment004
    _ = rowResidual cursor006 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3593 53 .sixHoles
        144115188075855872 32 cursor005 cursor006 segment005
    _ = rowResidual cursor007 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3593 53 .sixHoles
        144115188075855872 32 cursor006 cursor007 segment006
    _ = rowResidual cursor008 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3593 53 .sixHoles
        144115188075855872 32 cursor007 cursor008 segment007
    _ = rowResidual cursor009 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3593 53 .sixHoles
        144115188075855872 32 cursor008 cursor009 segment008
    _ = rowResidual cursor010 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3593 53 .sixHoles
        144115188075855872 32 cursor009 cursor010 segment009
    _ = rowResidual cursor011 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3593 53 .sixHoles
        144115188075855872 32 cursor010 cursor011 segment010
    _ = rowResidual cursor012 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3593 53 .sixHoles
        144115188075855872 32 cursor011 cursor012 segment011
    _ = rowResidual cursor013 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3593 53 .sixHoles
        144115188075855872 32 cursor012 cursor013 segment012
    _ = rowResidual cursor014 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3593 53 .sixHoles
        144115188075855872 32 cursor013 cursor014 segment013
    _ = rowResidual cursor015 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3593 53 .sixHoles
        144115188075855872 32 cursor014 cursor015 segment014
    _ = rowResidual cursor016 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3593 53 .sixHoles
        144115188075855872 32 cursor015 cursor016 segment015
    _ = rowResidual cursor017 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3593 53 .sixHoles
        144115188075855872 32 cursor016 cursor017 segment016
    _ = rowResidual cursor018 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3593 53 .sixHoles
        144115188075855872 32 cursor017 cursor018 segment017
    _ = rowResidual cursor019 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3593 53 .sixHoles
        144115188075855872 32 cursor018 cursor019 segment018
    _ = rowResidual cursor020 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3593 53 .sixHoles
        144115188075855872 32 cursor019 cursor020 segment019
    _ = rowResidual cursor021 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3593 53 .sixHoles
        144115188075855872 32 cursor020 cursor021 segment020
    _ = rowResidual cursor022 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3593 53 .sixHoles
        144115188075855872 32 cursor021 cursor022 segment021
    _ = rowResidual cursor023 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 3593 53 .sixHoles
        144115188075855872 32 cursor022 cursor023 segment022
    _ = some 0 := rfl

theorem position : sixHoleRows[8]? = some 3593 ∧
    sixHolesCells[8]? = some 0x1dae03eb1d75ba03bd7df6a13ad75ed1d75f5bdbebabed75bdf5d5bafeab18e3aeada75dfbdbdef5ffff501baf77eb751d77ef7add7bd6d6fef68000ffa8edadf575d776bebbebebaf5689cff5d4060fb5d6ded5ebab6ffabebdf5a00f76bbdaf7aeae8eb68dff7fffaf5776fbedebbbddef7d5ff6a3ae8ed7db6bef56ed39 := by decide +kernel

theorem accepted : test .sixHoles 3593 0x1dae03eb1d75ba03bd7df6a13ad75ed1d75f5bdbebabed75bdf5d5bafeab18e3aeada75dfbdbdef5ffff501baf77eb751d77ef7add7bd6d6fef68000ffa8edadf575d776bebbebebaf5689cff5d4060fb5d6ded5ebab6ffabebdf5a00f76bbdaf7aeae8eb68dff7fffaf5776fbedebbbddef7d5ff6a3ae8ed7db6bef56ed39 = true := by
  apply test_of_residual .sixHoles 3593 0x1dae03eb1d75ba03bd7df6a13ad75ed1d75f5bdbebabed75bdf5d5bafeab18e3aeada75dfbdbdef5ffff501baf77eb751d77ef7add7bd6d6fef68000ffa8edadf575d776bebbebebaf5689cff5d4060fb5d6ded5ebab6ffabebdf5a00f76bbdaf7aeae8eb68dff7fffaf5776fbedebbbddef7d5ff6a3ae8ed7db6bef56ed39
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [cutoff_exact]
    have h := residual_closed
    rw [initial] at h
    exact h

theorem closed : (searchMode 3593 53 .sixHoles).unresolved = 0 :=
  single _ _ _ accepted

end E1052Session9464.Row678.Segmented
