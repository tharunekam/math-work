import lemmas.E1052Session3beb.Row631.Initial
import lemmas.E1052Session3beb.Row631.Segment000
import lemmas.E1052Session3beb.Row631.Segment001
import lemmas.E1052Session3beb.Row631.Segment002
import lemmas.E1052Session3beb.Row631.Segment003
import lemmas.E1052Session3beb.Row631.Segment004
import lemmas.E1052Session3beb.Row631.Segment005
import lemmas.E1052Session3beb.Row631.Segment006
import lemmas.E1052Session3beb.Row631.Segment007
import lemmas.E1052Session3beb.Row631.Segment008
import lemmas.E1052Session3beb.Row631.Segment009
import lemmas.E1052Session3beb.Row631.Segment010
import lemmas.E1052Session3beb.Row631.Segment011
import lemmas.E1052Session3beb.Row631.Segment012
import lemmas.E1052Session3beb.Row631.Segment013
import lemmas.E1052Session3beb.Row631.Segment014
import lemmas.E1052Session3beb.Row631.Segment015
import lemmas.E1052Session3beb.Row631.Segment016
import lemmas.E1052Session3beb.Row631.Segment017
import lemmas.E1052Session3beb.Row631.Segment018
import lemmas.E1052Session3beb.Row631.Segment019

/-! Exact original row631.
Original search/certificates: Witeg/d425/324f/ced9 and inherited contributors.
Residual composition/adapter: sess-20261211-2242-f2f3.
Literal segmentation: sess-20261214-0600-3beb.
-/

namespace E1052Session3beb.Row631
open WitegForest H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem complete : denote cursor000 = some 0 :=
  residual000.trans (residual001.trans (residual002.trans (residual003.trans (residual004.trans (residual005.trans (residual006.trans (residual007.trans (residual008.trans (residual009.trans (residual010.trans (residual011.trans (residual012.trans (residual013.trans (residual014.trans (residual015.trans (residual016.trans (residual017.trans (residual018.trans (residual019.trans ((show denote cursor020 = some 0 from rfl)))))))))))))))))))))

end E1052Session3beb.Row631

namespace E1052H3Ced9.Remaining.Ordinary9749
open WitegForest WitegNumericInstructions WitegRejectedCover E1052Session3beb.Row631

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem position : ordinaryRows[244]? = some 9749 ∧
    ordinaryCells[244]? = some 0x1e0000ed1bac6e8375a3efa83a831ab77abeabed41ad6faebaefdbb1bbef7fd4768e80c7abbd1b8ff7dff5f7fdd7db5ff7fdd5803afb501dff57b7b51b1b751beddeddf6efbddfffeffffbfffeab6dda3fbfabb777bddfeffbdff7efedad1b7b7bd777bef7d5a37db6b5b37 := by
  decide +kernel

theorem accepted : test .ordinary 9749 0x1e0000ed1bac6e8375a3efa83a831ab77abeabed41ad6faebaefdbb1bbef7fd4768e80c7abbd1b8ff7dff5f7fdd7db5ff7fdd5803afb501dff57b7b51b1b751beddeddf6efbddfffeffffbfffeab6dda3fbfabb777bddfeffbdff7efedad1b7b7bd777bef7d5a37db6b5b37 = true := by
  apply H3ResidualF2f3.test_of_residual .ordinary 9749 0x1e0000ed1bac6e8375a3efa83a831ab77abeabed41ad6faebaefdbb1bbef7fd4768e80c7abbd1b8ff7dff5f7fdd7db5ff7fdd5803afb501dff57b7b51b1b751beddeddf6efbddfffeffffbfffeab6dda3fbfabb777bddfeffbdff7efedad1b7b7bd777bef7d5a37db6b5b37
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · change H3ResidualF2f3.residual WitegSingleExceptions.filter
      (WitegRawTerminals.valueAt (makeConfig 9749 53 .ordinary).tailCap
        (WitegDyadicFast.fastTable 9749 53 cut))
      (makeConfig 9749 53 .ordinary)
      [(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)]
      (expand (cell >>> 7)) = some 0
    rw [expanded]
    exact complete

theorem closed : (searchMode 9749 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary9749
