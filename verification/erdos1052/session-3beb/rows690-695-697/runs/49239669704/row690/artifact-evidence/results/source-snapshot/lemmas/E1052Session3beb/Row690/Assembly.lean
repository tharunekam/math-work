import lemmas.E1052Session3beb.Row690.Initial
import lemmas.E1052Session3beb.Row690.Segment000
import lemmas.E1052Session3beb.Row690.Segment001
import lemmas.E1052Session3beb.Row690.Segment002
import lemmas.E1052Session3beb.Row690.Segment003
import lemmas.E1052Session3beb.Row690.Segment004
import lemmas.E1052Session3beb.Row690.Segment005
import lemmas.E1052Session3beb.Row690.Segment006
import lemmas.E1052Session3beb.Row690.Segment007
import lemmas.E1052Session3beb.Row690.Segment008
import lemmas.E1052Session3beb.Row690.Segment009
import lemmas.E1052Session3beb.Row690.Segment010
import lemmas.E1052Session3beb.Row690.Segment011
import lemmas.E1052Session3beb.Row690.Segment012
import lemmas.E1052Session3beb.Row690.Segment013
import lemmas.E1052Session3beb.Row690.Segment014
import lemmas.E1052Session3beb.Row690.Segment015
import lemmas.E1052Session3beb.Row690.Segment016
import lemmas.E1052Session3beb.Row690.Segment017
import lemmas.E1052Session3beb.Row690.Segment018
import lemmas.E1052Session3beb.Row690.Segment019
import lemmas.E1052Session3beb.Row690.Segment020
import lemmas.E1052Session3beb.Row690.Segment021
import lemmas.E1052Session3beb.Row690.Segment022
import lemmas.E1052Session3beb.Row690.Segment023

/-! Exact original row690.
Original search/certificates: Witeg/d425/324f/ced9 and inherited contributors.
Residual composition/adapter: sess-20261211-2242-f2f3.
Literal segmentation: sess-20261214-0600-3beb.
-/

namespace E1052Session3beb.Row690
open WitegForest H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem complete : denote cursor000 = some 0 :=
  residual000.trans (residual001.trans (residual002.trans (residual003.trans (residual004.trans (residual005.trans (residual006.trans (residual007.trans (residual008.trans (residual009.trans (residual010.trans (residual011.trans (residual012.trans (residual013.trans (residual014.trans (residual015.trans (residual016.trans (residual017.trans (residual018.trans (residual019.trans (residual020.trans (residual021.trans (residual022.trans (residual023.trans ((show denote cursor024 = some 0 from rfl)))))))))))))))))))))))))

end E1052Session3beb.Row690

namespace E1052H3Ced9.Remaining.Ordinary7417
open WitegForest WitegNumericInstructions WitegRejectedCover E1052Session3beb.Row690

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem position : ordinaryRows[161]? = some 7417 ∧
    ordinaryCells[161]? = some 0x3d007a3d1df5baeeba89e827c01e8f5dea27aeb744f8fffff57ff7ff7ff6a0000000000fb475df5bb7a8000e803aedbbd47d46ffafaffba83d076da7af6a1d53a7776bffefffbfb576bd5bb741ff7ad1c06ddefab6d7fdeb5ed80efbf576b6faeb5ffbab6dda3ada36f63bb5dbd5fdfedbefbd777bf6fef7dfead1f6a375b75fb6fab5b36 := by
  decide +kernel

theorem accepted : test .ordinary 7417 0x3d007a3d1df5baeeba89e827c01e8f5dea27aeb744f8fffff57ff7ff7ff6a0000000000fb475df5bb7a8000e803aedbbd47d46ffafaffba83d076da7af6a1d53a7776bffefffbfb576bd5bb741ff7ad1c06ddefab6d7fdeb5ed80efbf576b6faeb5ffbab6dda3ada36f63bb5dbd5fdfedbefbd777bf6fef7dfead1f6a375b75fb6fab5b36 = true := by
  apply H3ResidualF2f3.test_of_residual .ordinary 7417 0x3d007a3d1df5baeeba89e827c01e8f5dea27aeb744f8fffff57ff7ff7ff6a0000000000fb475df5bb7a8000e803aedbbd47d46ffafaffba83d076da7af6a1d53a7776bffefffbfb576bd5bb741ff7ad1c06ddefab6d7fdeb5ed80efbf576b6faeb5ffbab6dda3ada36f63bb5dbd5fdfedbefbd777bf6fef7dfead1f6a375b75fb6fab5b36
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · change H3ResidualF2f3.residual WitegSingleExceptions.filter
      (WitegRawTerminals.valueAt (makeConfig 7417 53 .ordinary).tailCap
        (WitegDyadicFast.fastTable 7417 53 cut))
      (makeConfig 7417 53 .ordinary)
      [(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)]
      (expand (cell >>> 7)) = some 0
    rw [expanded]
    exact complete

theorem closed : (searchMode 7417 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary7417
