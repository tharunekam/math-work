import lemmas.E1052Session3beb.Row710.Initial
import lemmas.E1052Session3beb.Row710.Segment000
import lemmas.E1052Session3beb.Row710.Segment001
import lemmas.E1052Session3beb.Row710.Segment002
import lemmas.E1052Session3beb.Row710.Segment003
import lemmas.E1052Session3beb.Row710.Segment004
import lemmas.E1052Session3beb.Row710.Segment005
import lemmas.E1052Session3beb.Row710.Segment006
import lemmas.E1052Session3beb.Row710.Segment007
import lemmas.E1052Session3beb.Row710.Segment008
import lemmas.E1052Session3beb.Row710.Segment009
import lemmas.E1052Session3beb.Row710.Segment010
import lemmas.E1052Session3beb.Row710.Segment011
import lemmas.E1052Session3beb.Row710.Segment012
import lemmas.E1052Session3beb.Row710.Segment013
import lemmas.E1052Session3beb.Row710.Segment014
import lemmas.E1052Session3beb.Row710.Segment015
import lemmas.E1052Session3beb.Row710.Segment016
import lemmas.E1052Session3beb.Row710.Segment017
import lemmas.E1052Session3beb.Row710.Segment018
import lemmas.E1052Session3beb.Row710.Segment019
import lemmas.E1052Session3beb.Row710.Segment020
import lemmas.E1052Session3beb.Row710.Segment021
import lemmas.E1052Session3beb.Row710.Segment022
import lemmas.E1052Session3beb.Row710.Segment023
import lemmas.E1052Session3beb.Row710.Segment024
import lemmas.E1052Session3beb.Row710.Segment025
import lemmas.E1052Session3beb.Row710.Segment026

/-! Exact original row710.
Original search/certificates: Witeg/d425/324f/ced9 and inherited contributors.
Residual composition/adapter: sess-20261211-2242-f2f3.
Literal segmentation: sess-20261214-0600-3beb.
-/

namespace E1052Session3beb.Row710
open WitegForest H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem complete : denote cursor000 = some 0 :=
  residual000.trans (residual001.trans (residual002.trans (residual003.trans (residual004.trans (residual005.trans (residual006.trans (residual007.trans (residual008.trans (residual009.trans (residual010.trans (residual011.trans (residual012.trans (residual013.trans (residual014.trans (residual015.trans (residual016.trans (residual017.trans (residual018.trans (residual019.trans (residual020.trans (residual021.trans (residual022.trans (residual023.trans (residual024.trans (residual025.trans (residual026.trans ((show denote cursor027 = some 0 from rfl))))))))))))))))))))))))))))

end E1052Session3beb.Row710

namespace E1052H3Ced9.Remaining.Ordinary12589
open WitegForest WitegNumericInstructions WitegRejectedCover E1052Session3beb.Row710

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem position : ordinaryRows[354]? = some 12589 ∧
    ordinaryCells[354]? = some 0x1fbf57ff7ff563fffeb58fb7abffefeaddef7df7d775db7ac007da3ddbeaeb7abafd757abac6f5b5eed04f4f7ed7fd475dada3007475f5bd63bb5d4f6bfead7db077ed6f7def7a0f501ff5e80e3b5ddaeff5dfeb5fd5eadd6df6b6faf1efbaf7de8eb758d7a3db77bdf7df5fdbefb5efbd7f5dfff7ffedeffb1b6ddb7efbfedff7ab413d51bba3b76b6baebed7ddbebab5b2b := by
  decide +kernel

theorem accepted : test .ordinary 12589 0x1fbf57ff7ff563fffeb58fb7abffefeaddef7df7d775db7ac007da3ddbeaeb7abafd757abac6f5b5eed04f4f7ed7fd475dada3007475f5bd63bb5d4f6bfead7db077ed6f7def7a0f501ff5e80e3b5ddaeff5dfeb5fd5eadd6df6b6faf1efbaf7de8eb758d7a3db77bdf7df5fdbefb5efbd7f5dfff7ffedeffb1b6ddb7efbfedff7ab413d51bba3b76b6baebed7ddbebab5b2b = true := by
  apply H3ResidualF2f3.test_of_residual .ordinary 12589 0x1fbf57ff7ff563fffeb58fb7abffefeaddef7df7d775db7ac007da3ddbeaeb7abafd757abac6f5b5eed04f4f7ed7fd475dada3007475f5bd63bb5d4f6bfead7db077ed6f7def7a0f501ff5e80e3b5ddaeff5dfeb5fd5eadd6df6b6faf1efbaf7de8eb758d7a3db77bdf7df5fdbefb5efbd7f5dfff7ffedeffb1b6ddb7efbfedff7ab413d51bba3b76b6baebed7ddbebab5b2b
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · change H3ResidualF2f3.residual WitegSingleExceptions.filter
      (WitegRawTerminals.valueAt (makeConfig 12589 53 .ordinary).tailCap
        (WitegDyadicFast.fastTable 12589 53 cut))
      (makeConfig 12589 53 .ordinary)
      [(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)]
      (expand (cell >>> 7)) = some 0
    rw [expanded]
    exact complete

theorem closed : (searchMode 12589 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary12589
