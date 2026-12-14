import lemmas.E1052Session3beb.Row712.Initial
import lemmas.E1052Session3beb.Row712.Segment000
import lemmas.E1052Session3beb.Row712.Segment001
import lemmas.E1052Session3beb.Row712.Segment002
import lemmas.E1052Session3beb.Row712.Segment003
import lemmas.E1052Session3beb.Row712.Segment004
import lemmas.E1052Session3beb.Row712.Segment005
import lemmas.E1052Session3beb.Row712.Segment006
import lemmas.E1052Session3beb.Row712.Segment007
import lemmas.E1052Session3beb.Row712.Segment008
import lemmas.E1052Session3beb.Row712.Segment009
import lemmas.E1052Session3beb.Row712.Segment010
import lemmas.E1052Session3beb.Row712.Segment011
import lemmas.E1052Session3beb.Row712.Segment012
import lemmas.E1052Session3beb.Row712.Segment013
import lemmas.E1052Session3beb.Row712.Segment014
import lemmas.E1052Session3beb.Row712.Segment015
import lemmas.E1052Session3beb.Row712.Segment016
import lemmas.E1052Session3beb.Row712.Segment017
import lemmas.E1052Session3beb.Row712.Segment018
import lemmas.E1052Session3beb.Row712.Segment019
import lemmas.E1052Session3beb.Row712.Segment020
import lemmas.E1052Session3beb.Row712.Segment021
import lemmas.E1052Session3beb.Row712.Segment022
import lemmas.E1052Session3beb.Row712.Segment023
import lemmas.E1052Session3beb.Row712.Segment024
import lemmas.E1052Session3beb.Row712.Segment025
import lemmas.E1052Session3beb.Row712.Segment026

/-! Exact original row712.
Original search/certificates: Witeg/d425/324f/ced9 and inherited contributors.
Residual composition/adapter: sess-20261211-2242-f2f3.
Literal segmentation: sess-20261214-0600-3beb.
-/

namespace E1052Session3beb.Row712
open WitegForest H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem complete : denote cursor000 = some 0 :=
  residual000.trans (residual001.trans (residual002.trans (residual003.trans (residual004.trans (residual005.trans (residual006.trans (residual007.trans (residual008.trans (residual009.trans (residual010.trans (residual011.trans (residual012.trans (residual013.trans (residual014.trans (residual015.trans (residual016.trans (residual017.trans (residual018.trans (residual019.trans (residual020.trans (residual021.trans (residual022.trans (residual023.trans (residual024.trans (residual025.trans (residual026.trans ((show denote cursor027 = some 0 from rfl))))))))))))))))))))))))))))

end E1052Session3beb.Row712

namespace E1052H3Ced9.Remaining.Ordinary4001
open WitegForest WitegNumericInstructions WitegRejectedCover E1052Session3beb.Row712

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem position : ordinaryRows[39]? = some 4001 ∧
    ordinaryCells[39]? = some 0x780000faf47d6dd07b6e8eba03e8fafb5b1b5baeef7a83bababeedb751dafbd68f7d5dd7dd7fffdffff7fffda837f7fdff7fd5eddf7dafab007d7fff77fffbfffeffffaa3faffffbfffeffffb56fd1fafadf7dbebed5d75ff57db4000007afaeaffebbab063ad7bab1efa800e8fad75ff501ddd5f563df5dd7775dd7dadafbdf5f6ac76beaeedf77aeef77bdf568ed7db6b5b33 := by
  decide +kernel

theorem accepted : test .ordinary 4001 0x780000faf47d6dd07b6e8eba03e8fafb5b1b5baeef7a83bababeedb751dafbd68f7d5dd7dd7fffdffff7fffda837f7fdff7fd5eddf7dafab007d7fff77fffbfffeffffaa3faffffbfffeffffb56fd1fafadf7dbebed5d75ff57db4000007afaeaffebbab063ad7bab1efa800e8fad75ff501ddd5f563df5dd7775dd7dadafbdf5f6ac76beaeedf77aeef77bdf568ed7db6b5b33 = true := by
  apply H3ResidualF2f3.test_of_residual .ordinary 4001 0x780000faf47d6dd07b6e8eba03e8fafb5b1b5baeef7a83bababeedb751dafbd68f7d5dd7dd7fffdffff7fffda837f7fdff7fd5eddf7dafab007d7fff77fffbfffeffffaa3faffffbfffeffffb56fd1fafadf7dbebed5d75ff57db4000007afaeaffebbab063ad7bab1efa800e8fad75ff501ddd5f563df5dd7775dd7dadafbdf5f6ac76beaeedf77aeef77bdf568ed7db6b5b33
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · change H3ResidualF2f3.residual WitegSingleExceptions.filter
      (WitegRawTerminals.valueAt (makeConfig 4001 53 .ordinary).tailCap
        (WitegDyadicFast.fastTable 4001 53 cut))
      (makeConfig 4001 53 .ordinary)
      [(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)]
      (expand (cell >>> 7)) = some 0
    rw [expanded]
    exact complete

theorem closed : (searchMode 4001 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary4001
