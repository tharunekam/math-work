import lemmas.E1052Session3beb.Row695.Initial
import lemmas.E1052Session3beb.Row695.Segment000
import lemmas.E1052Session3beb.Row695.Segment001
import lemmas.E1052Session3beb.Row695.Segment002
import lemmas.E1052Session3beb.Row695.Segment003
import lemmas.E1052Session3beb.Row695.Segment004
import lemmas.E1052Session3beb.Row695.Segment005
import lemmas.E1052Session3beb.Row695.Segment006
import lemmas.E1052Session3beb.Row695.Segment007
import lemmas.E1052Session3beb.Row695.Segment008
import lemmas.E1052Session3beb.Row695.Segment009
import lemmas.E1052Session3beb.Row695.Segment010
import lemmas.E1052Session3beb.Row695.Segment011
import lemmas.E1052Session3beb.Row695.Segment012
import lemmas.E1052Session3beb.Row695.Segment013
import lemmas.E1052Session3beb.Row695.Segment014
import lemmas.E1052Session3beb.Row695.Segment015
import lemmas.E1052Session3beb.Row695.Segment016
import lemmas.E1052Session3beb.Row695.Segment017
import lemmas.E1052Session3beb.Row695.Segment018
import lemmas.E1052Session3beb.Row695.Segment019
import lemmas.E1052Session3beb.Row695.Segment020
import lemmas.E1052Session3beb.Row695.Segment021
import lemmas.E1052Session3beb.Row695.Segment022
import lemmas.E1052Session3beb.Row695.Segment023

/-! Exact original row695.
Original search/certificates: Witeg/d425/324f/ced9 and inherited contributors.
Residual composition/adapter: sess-20261211-2242-f2f3.
Literal segmentation: sess-20261214-0600-3beb.
-/

namespace E1052Session3beb.Row695
open WitegForest H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem complete : denote cursor000 = some 0 :=
  residual000.trans (residual001.trans (residual002.trans (residual003.trans (residual004.trans (residual005.trans (residual006.trans (residual007.trans (residual008.trans (residual009.trans (residual010.trans (residual011.trans (residual012.trans (residual013.trans (residual014.trans (residual015.trans (residual016.trans (residual017.trans (residual018.trans (residual019.trans (residual020.trans (residual021.trans (residual022.trans (residual023.trans ((show denote cursor024 = some 0 from rfl)))))))))))))))))))))))))

end E1052Session3beb.Row695

namespace E1052H3Ced9.Remaining.Ordinary10453
open WitegForest WitegNumericInstructions WitegRejectedCover E1052Session3beb.Row695

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem position : ordinaryRows[269]? = some 10453 ∧
    ordinaryCells[269]? = some 0x7f6d7001f7d5da3bbb007475803d75efabe83ad1efafb7aeededddfb768f51d756badb76ea3aebbbaebd75d77affb51baf5f51ff51badd7575d7b575bba83ea7deeddfffebbfd7fdffff55ff57a8ed007507be83adf5f50063f51d07df7d440dd78f7d7df5f57b5babaddebf55aedbdef56bb763da3ed5b7bdfd7f6ef76f7bead1db5dedbab5b2f := by
  decide +kernel

theorem accepted : test .ordinary 10453 0x7f6d7001f7d5da3bbb007475803d75efabe83ad1efafb7aeededddfb768f51d756badb76ea3aebbbaebd75d77affb51baf5f51ff51badd7575d7b575bba83ea7deeddfffebbfd7fdffff55ff57a8ed007507be83adf5f50063f51d07df7d440dd78f7d7df5f57b5babaddebf55aedbdef56bb763da3ed5b7bdfd7f6ef76f7bead1db5dedbab5b2f = true := by
  apply H3ResidualF2f3.test_of_residual .ordinary 10453 0x7f6d7001f7d5da3bbb007475803d75efabe83ad1efafb7aeededddfb768f51d756badb76ea3aebbbaebd75d77affb51baf5f51ff51badd7575d7b575bba83ea7deeddfffebbfd7fdffff55ff57a8ed007507be83adf5f50063f51d07df7d440dd78f7d7df5f57b5babaddebf55aedbdef56bb763da3ed5b7bdfd7f6ef76f7bead1db5dedbab5b2f
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · change H3ResidualF2f3.residual WitegSingleExceptions.filter
      (WitegRawTerminals.valueAt (makeConfig 10453 53 .ordinary).tailCap
        (WitegDyadicFast.fastTable 10453 53 cut))
      (makeConfig 10453 53 .ordinary)
      [(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)]
      (expand (cell >>> 7)) = some 0
    rw [expanded]
    exact complete

theorem closed : (searchMode 10453 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary10453
