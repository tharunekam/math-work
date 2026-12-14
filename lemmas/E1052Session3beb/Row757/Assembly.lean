import lemmas.E1052Session3beb.Row757.Initial
import lemmas.E1052Session3beb.Row757.Segment000
import lemmas.E1052Session3beb.Row757.Segment001
import lemmas.E1052Session3beb.Row757.Segment002
import lemmas.E1052Session3beb.Row757.Segment003
import lemmas.E1052Session3beb.Row757.Segment004
import lemmas.E1052Session3beb.Row757.Segment005
import lemmas.E1052Session3beb.Row757.Segment006
import lemmas.E1052Session3beb.Row757.Segment007
import lemmas.E1052Session3beb.Row757.Segment008
import lemmas.E1052Session3beb.Row757.Segment009
import lemmas.E1052Session3beb.Row757.Segment010
import lemmas.E1052Session3beb.Row757.Segment011
import lemmas.E1052Session3beb.Row757.Segment012
import lemmas.E1052Session3beb.Row757.Segment013
import lemmas.E1052Session3beb.Row757.Segment014
import lemmas.E1052Session3beb.Row757.Segment015
import lemmas.E1052Session3beb.Row757.Segment016
import lemmas.E1052Session3beb.Row757.Segment017
import lemmas.E1052Session3beb.Row757.Segment018
import lemmas.E1052Session3beb.Row757.Segment019
import lemmas.E1052Session3beb.Row757.Segment020
import lemmas.E1052Session3beb.Row757.Segment021
import lemmas.E1052Session3beb.Row757.Segment022
import lemmas.E1052Session3beb.Row757.Segment023
import lemmas.E1052Session3beb.Row757.Segment024
import lemmas.E1052Session3beb.Row757.Segment025
import lemmas.E1052Session3beb.Row757.Segment026
import lemmas.E1052Session3beb.Row757.Segment027
import lemmas.E1052Session3beb.Row757.Segment028
import lemmas.E1052Session3beb.Row757.Segment029
import lemmas.E1052Session3beb.Row757.Segment030
import lemmas.E1052Session3beb.Row757.Segment031
import lemmas.E1052Session3beb.Row757.Segment032

/-! Exact original row757.
Original search/certificates: Witeg/d425/324f/ced9 and inherited contributors.
Residual composition/adapter: sess-20261211-2242-f2f3.
Literal segmentation: sess-20261214-0600-3beb.
-/

namespace E1052Session3beb.Row757
open WitegForest H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem complete : denote cursor000 = some 0 :=
  residual000.trans (residual001.trans (residual002.trans (residual003.trans (residual004.trans (residual005.trans (residual006.trans (residual007.trans (residual008.trans (residual009.trans (residual010.trans (residual011.trans (residual012.trans (residual013.trans (residual014.trans (residual015.trans (residual016.trans (residual017.trans (residual018.trans (residual019.trans (residual020.trans (residual021.trans (residual022.trans (residual023.trans (residual024.trans (residual025.trans (residual026.trans (residual027.trans (residual028.trans (residual029.trans (residual030.trans (residual031.trans (residual032.trans ((show denote cursor033 = some 0 from rfl))))))))))))))))))))))))))))))))))

end E1052Session3beb.Row757

namespace E1052H3Ced9.Remaining.Ordinary8609
open WitegForest WitegNumericInstructions WitegRejectedCover E1052Session3beb.Row757

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem position : ordinaryRows[200]? = some 8609 ∧
    ordinaryCells[200]? = some 0x6374007defdb56f7abdad80003feb5fa8ebdf5775007eb5bea3afb5d5d76eb75defabda9bb5dd77afb757dea03feb5f506fad6fababb57500063a8eba3ad75dab6ff7fdff6a03751aed4775bad7d5d5f5f5768fad001d6da0fab6bb5dad001da83b51d5d68376bbaeadda87d5d5bb5eb1d6ebbfd5f7d5ddfdf5bbbdeffbfeffb7fdff7dfdfd7576d476b7b1f7addabeb475776fbd5f6d6f7d75daedbeb5eedadd7f68ffb5af6d7dadb5d7af6efbd7778eef7ef7b7bfd5a031f6fb6fab5b36 := by
  decide +kernel

theorem accepted : test .ordinary 8609 0x6374007defdb56f7abdad80003feb5fa8ebdf5775007eb5bea3afb5d5d76eb75defabda9bb5dd77afb757dea03feb5f506fad6fababb57500063a8eba3ad75dab6ff7fdff6a03751aed4775bad7d5d5f5f5768fad001d6da0fab6bb5dad001da83b51d5d68376bbaeadda87d5d5bb5eb1d6ebbfd5f7d5ddfdf5bbbdeffbfeffb7fdff7dfdfd7576d476b7b1f7addabeb475776fbd5f6d6f7d75daedbeb5eedadd7f68ffb5af6d7dadb5d7af6efbd7778eef7ef7b7bfd5a031f6fb6fab5b36 = true := by
  apply H3ResidualF2f3.test_of_residual .ordinary 8609 0x6374007defdb56f7abdad80003feb5fa8ebdf5775007eb5bea3afb5d5d76eb75defabda9bb5dd77afb757dea03feb5f506fad6fababb57500063a8eba3ad75dab6ff7fdff6a03751aed4775bad7d5d5f5f5768fad001d6da0fab6bb5dad001da83b51d5d68376bbaeadda87d5d5bb5eb1d6ebbfd5f7d5ddfdf5bbbdeffbfeffb7fdff7dfdfd7576d476b7b1f7addabeb475776fbd5f6d6f7d75daedbeb5eedadd7f68ffb5af6d7dadb5d7af6efbd7778eef7ef7b7bfd5a031f6fb6fab5b36
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · change H3ResidualF2f3.residual WitegSingleExceptions.filter
      (WitegRawTerminals.valueAt (makeConfig 8609 53 .ordinary).tailCap
        (WitegDyadicFast.fastTable 8609 53 cut))
      (makeConfig 8609 53 .ordinary)
      [(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)]
      (expand (cell >>> 7)) = some 0
    rw [expanded]
    exact complete

theorem closed : (searchMode 8609 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary8609
