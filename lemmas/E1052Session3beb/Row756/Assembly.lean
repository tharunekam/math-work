import lemmas.E1052Session3beb.Row756.Initial
import lemmas.E1052Session3beb.Row756.Segment000
import lemmas.E1052Session3beb.Row756.Segment001
import lemmas.E1052Session3beb.Row756.Segment002
import lemmas.E1052Session3beb.Row756.Segment003
import lemmas.E1052Session3beb.Row756.Segment004
import lemmas.E1052Session3beb.Row756.Segment005
import lemmas.E1052Session3beb.Row756.Segment006
import lemmas.E1052Session3beb.Row756.Segment007
import lemmas.E1052Session3beb.Row756.Segment008
import lemmas.E1052Session3beb.Row756.Segment009
import lemmas.E1052Session3beb.Row756.Segment010
import lemmas.E1052Session3beb.Row756.Segment011
import lemmas.E1052Session3beb.Row756.Segment012
import lemmas.E1052Session3beb.Row756.Segment013
import lemmas.E1052Session3beb.Row756.Segment014
import lemmas.E1052Session3beb.Row756.Segment015
import lemmas.E1052Session3beb.Row756.Segment016
import lemmas.E1052Session3beb.Row756.Segment017
import lemmas.E1052Session3beb.Row756.Segment018
import lemmas.E1052Session3beb.Row756.Segment019
import lemmas.E1052Session3beb.Row756.Segment020
import lemmas.E1052Session3beb.Row756.Segment021
import lemmas.E1052Session3beb.Row756.Segment022
import lemmas.E1052Session3beb.Row756.Segment023
import lemmas.E1052Session3beb.Row756.Segment024
import lemmas.E1052Session3beb.Row756.Segment025
import lemmas.E1052Session3beb.Row756.Segment026
import lemmas.E1052Session3beb.Row756.Segment027
import lemmas.E1052Session3beb.Row756.Segment028
import lemmas.E1052Session3beb.Row756.Segment029
import lemmas.E1052Session3beb.Row756.Segment030
import lemmas.E1052Session3beb.Row756.Segment031
import lemmas.E1052Session3beb.Row756.Segment032
import lemmas.E1052Session3beb.Row756.Segment033

/-! Exact original row756.
Original search/certificates: Witeg/d425/324f/ced9 and inherited contributors.
Residual composition/adapter: sess-20261211-2242-f2f3.
Literal segmentation: sess-20261214-0600-3beb.
-/

namespace E1052Session3beb.Row756
open WitegForest H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem complete : denote cursor000 = some 0 :=
  residual000.trans (residual001.trans (residual002.trans (residual003.trans (residual004.trans (residual005.trans (residual006.trans (residual007.trans (residual008.trans (residual009.trans (residual010.trans (residual011.trans (residual012.trans (residual013.trans (residual014.trans (residual015.trans (residual016.trans (residual017.trans (residual018.trans (residual019.trans (residual020.trans (residual021.trans (residual022.trans (residual023.trans (residual024.trans (residual025.trans (residual026.trans (residual027.trans (residual028.trans (residual029.trans (residual030.trans (residual031.trans (residual032.trans (residual033.trans ((show denote cursor034 = some 0 from rfl)))))))))))))))))))))))))))))))))))

end E1052Session3beb.Row756

namespace E1052H3Ced9.Remaining.Ordinary14537
open WitegForest WitegNumericInstructions WitegRejectedCover E1052Session3beb.Row756

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem position : ordinaryRows[433]? = some 14537 ∧
    ordinaryCells[433]? = some 0x3eaebfbbfaeadb7d47abd1dbea37a9d7efdfbf547bf7df6fdf7bd5daf56faadba003adbdadbdeb7bf6a37beeb7f68375d6c63f6af5eb7f7b41f7ed6809ebaeaedd7eb6b5eabae3bfbf7bd5ed58fabefdad7b603b5fadd1dbadafbeaed7db5df5adf576fab6eaeff7fd7fdabb5dad768003bd68fad1d8fad1d8e0036fabbb5f7beafbd7756d6dd6d1f56f63ebf5ddadf57f7fb6ef7debbbdfb7def7beff57fda803efbed7aeb5f7feaeb7db5baeed6fa8edb756c1d68ddfb6fabef56ed34 := by
  decide +kernel

theorem accepted : test .ordinary 14537 0x3eaebfbbfaeadb7d47abd1dbea37a9d7efdfbf547bf7df6fdf7bd5daf56faadba003adbdadbdeb7bf6a37beeb7f68375d6c63f6af5eb7f7b41f7ed6809ebaeaedd7eb6b5eabae3bfbf7bd5ed58fabefdad7b603b5fadd1dbadafbeaed7db5df5adf576fab6eaeff7fd7fdabb5dad768003bd68fad1d8fad1d8e0036fabbb5f7beafbd7756d6dd6d1f56f63ebf5ddadf57f7fb6ef7debbbdfb7def7beff57fda803efbed7aeb5f7feaeb7db5baeed6fa8edb756c1d68ddfb6fabef56ed34 = true := by
  apply H3ResidualF2f3.test_of_residual .ordinary 14537 0x3eaebfbbfaeadb7d47abd1dbea37a9d7efdfbf547bf7df6fdf7bd5daf56faadba003adbdadbdeb7bf6a37beeb7f68375d6c63f6af5eb7f7b41f7ed6809ebaeaedd7eb6b5eabae3bfbf7bd5ed58fabefdad7b603b5fadd1dbadafbeaed7db5df5adf576fab6eaeff7fd7fdabb5dad768003bd68fad1d8fad1d8e0036fabbb5f7beafbd7756d6dd6d1f56f63ebf5ddadf57f7fb6ef7debbbdfb7def7beff57fda803efbed7aeb5f7feaeb7db5baeed6fa8edb756c1d68ddfb6fabef56ed34
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · change H3ResidualF2f3.residual WitegSingleExceptions.filter
      (WitegRawTerminals.valueAt (makeConfig 14537 53 .ordinary).tailCap
        (WitegDyadicFast.fastTable 14537 53 cut))
      (makeConfig 14537 53 .ordinary)
      [(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)]
      (expand (cell >>> 7)) = some 0
    rw [expanded]
    exact complete

theorem closed : (searchMode 14537 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary14537
