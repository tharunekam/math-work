import lemmas.E1052Session3beb.Row737.Initial
import lemmas.E1052Session3beb.Row737.Segment000
import lemmas.E1052Session3beb.Row737.Segment001
import lemmas.E1052Session3beb.Row737.Segment002
import lemmas.E1052Session3beb.Row737.Segment003
import lemmas.E1052Session3beb.Row737.Segment004
import lemmas.E1052Session3beb.Row737.Segment005
import lemmas.E1052Session3beb.Row737.Segment006
import lemmas.E1052Session3beb.Row737.Segment007
import lemmas.E1052Session3beb.Row737.Segment008
import lemmas.E1052Session3beb.Row737.Segment009
import lemmas.E1052Session3beb.Row737.Segment010
import lemmas.E1052Session3beb.Row737.Segment011
import lemmas.E1052Session3beb.Row737.Segment012
import lemmas.E1052Session3beb.Row737.Segment013
import lemmas.E1052Session3beb.Row737.Segment014
import lemmas.E1052Session3beb.Row737.Segment015
import lemmas.E1052Session3beb.Row737.Segment016
import lemmas.E1052Session3beb.Row737.Segment017
import lemmas.E1052Session3beb.Row737.Segment018
import lemmas.E1052Session3beb.Row737.Segment019
import lemmas.E1052Session3beb.Row737.Segment020
import lemmas.E1052Session3beb.Row737.Segment021
import lemmas.E1052Session3beb.Row737.Segment022
import lemmas.E1052Session3beb.Row737.Segment023
import lemmas.E1052Session3beb.Row737.Segment024
import lemmas.E1052Session3beb.Row737.Segment025
import lemmas.E1052Session3beb.Row737.Segment026
import lemmas.E1052Session3beb.Row737.Segment027
import lemmas.E1052Session3beb.Row737.Segment028
import lemmas.E1052Session3beb.Row737.Segment029
import lemmas.E1052Session3beb.Row737.Segment030

/-! Exact original row737.
Original search/certificates: Witeg/d425/324f/ced9 and inherited contributors.
Residual composition/adapter: sess-20261211-2242-f2f3.
Literal segmentation: sess-20261214-0600-3beb.
-/

namespace E1052Session3beb.Row737
open WitegForest H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem complete : denote cursor000 = some 0 :=
  residual000.trans (residual001.trans (residual002.trans (residual003.trans (residual004.trans (residual005.trans (residual006.trans (residual007.trans (residual008.trans (residual009.trans (residual010.trans (residual011.trans (residual012.trans (residual013.trans (residual014.trans (residual015.trans (residual016.trans (residual017.trans (residual018.trans (residual019.trans (residual020.trans (residual021.trans (residual022.trans (residual023.trans (residual024.trans (residual025.trans (residual026.trans (residual027.trans (residual028.trans (residual029.trans (residual030.trans ((show denote cursor031 = some 0 from rfl))))))))))))))))))))))))))))))))

end E1052Session3beb.Row737

namespace E1052H3Ced9.Remaining.Ordinary10597
open WitegForest WitegNumericInstructions WitegRejectedCover E1052Session3beb.Row737

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem position : ordinaryRows[274]? = some 10597 ∧
    ordinaryCells[274]? = some 0x3eb6803077fd6ffd7a8f5edf777fd7513e80273bf5ffff5ffff5ac018fab68dd603febfeb5d7afbf75d5fefeffb7d75f51b77bdfdf6bfffef5bdebefb5ebb5bd63eb7fb7a00ffbfeafdbdf57568675d7fffdffff55b1bfffd5ed1db683c7beaf51dada37571f51efab7dbac746fabd5efb7bd07fffa803776bddbbb7d7beaeef5ddbbbefabd77f7fb7bfec1d7577abdf7bfedff7ab46faba0f407a0fab7476d7d5f76faead7d5f6d2f := by
  decide +kernel

theorem accepted : test .ordinary 10597 0x3eb6803077fd6ffd7a8f5edf777fd7513e80273bf5ffff5ffff5ac018fab68dd603febfeb5d7afbf75d5fefeffb7d75f51b77bdfdf6bfffef5bdebefb5ebb5bd63eb7fb7a00ffbfeafdbdf57568675d7fffdffff55b1bfffd5ed1db683c7beaf51dada37571f51efab7dbac746fabd5efb7bd07fffa803776bddbbb7d7beaeef5ddbbbefabd77f7fb7bfec1d7577abdf7bfedff7ab46faba0f407a0fab7476d7d5f76faead7d5f6d2f = true := by
  apply H3ResidualF2f3.test_of_residual .ordinary 10597 0x3eb6803077fd6ffd7a8f5edf777fd7513e80273bf5ffff5ffff5ac018fab68dd603febfeb5d7afbf75d5fefeffb7d75f51b77bdfdf6bfffef5bdebefb5ebb5bd63eb7fb7a00ffbfeafdbdf57568675d7fffdffff55b1bfffd5ed1db683c7beaf51dada37571f51efab7dbac746fabd5efb7bd07fffa803776bddbbb7d7beaeef5ddbbbefabd77f7fb7bfec1d7577abdf7bfedff7ab46faba0f407a0fab7476d7d5f76faead7d5f6d2f
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · change H3ResidualF2f3.residual WitegSingleExceptions.filter
      (WitegRawTerminals.valueAt (makeConfig 10597 53 .ordinary).tailCap
        (WitegDyadicFast.fastTable 10597 53 cut))
      (makeConfig 10597 53 .ordinary)
      [(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)]
      (expand (cell >>> 7)) = some 0
    rw [expanded]
    exact complete

theorem closed : (searchMode 10597 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary10597
