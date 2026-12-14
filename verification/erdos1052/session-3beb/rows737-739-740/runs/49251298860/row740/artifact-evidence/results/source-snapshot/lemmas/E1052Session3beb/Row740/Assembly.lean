import lemmas.E1052Session3beb.Row740.Initial
import lemmas.E1052Session3beb.Row740.Segment000
import lemmas.E1052Session3beb.Row740.Segment001
import lemmas.E1052Session3beb.Row740.Segment002
import lemmas.E1052Session3beb.Row740.Segment003
import lemmas.E1052Session3beb.Row740.Segment004
import lemmas.E1052Session3beb.Row740.Segment005
import lemmas.E1052Session3beb.Row740.Segment006
import lemmas.E1052Session3beb.Row740.Segment007
import lemmas.E1052Session3beb.Row740.Segment008
import lemmas.E1052Session3beb.Row740.Segment009
import lemmas.E1052Session3beb.Row740.Segment010
import lemmas.E1052Session3beb.Row740.Segment011
import lemmas.E1052Session3beb.Row740.Segment012
import lemmas.E1052Session3beb.Row740.Segment013
import lemmas.E1052Session3beb.Row740.Segment014
import lemmas.E1052Session3beb.Row740.Segment015
import lemmas.E1052Session3beb.Row740.Segment016
import lemmas.E1052Session3beb.Row740.Segment017
import lemmas.E1052Session3beb.Row740.Segment018
import lemmas.E1052Session3beb.Row740.Segment019
import lemmas.E1052Session3beb.Row740.Segment020
import lemmas.E1052Session3beb.Row740.Segment021
import lemmas.E1052Session3beb.Row740.Segment022
import lemmas.E1052Session3beb.Row740.Segment023
import lemmas.E1052Session3beb.Row740.Segment024
import lemmas.E1052Session3beb.Row740.Segment025
import lemmas.E1052Session3beb.Row740.Segment026
import lemmas.E1052Session3beb.Row740.Segment027
import lemmas.E1052Session3beb.Row740.Segment028
import lemmas.E1052Session3beb.Row740.Segment029
import lemmas.E1052Session3beb.Row740.Segment030

/-! Exact original row740.
Original search/certificates: Witeg/d425/324f/ced9 and inherited contributors.
Residual composition/adapter: sess-20261211-2242-f2f3.
Literal segmentation: sess-20261214-0600-3beb.
-/

namespace E1052Session3beb.Row740
open WitegForest H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem complete : denote cursor000 = some 0 :=
  residual000.trans (residual001.trans (residual002.trans (residual003.trans (residual004.trans (residual005.trans (residual006.trans (residual007.trans (residual008.trans (residual009.trans (residual010.trans (residual011.trans (residual012.trans (residual013.trans (residual014.trans (residual015.trans (residual016.trans (residual017.trans (residual018.trans (residual019.trans (residual020.trans (residual021.trans (residual022.trans (residual023.trans (residual024.trans (residual025.trans (residual026.trans (residual027.trans (residual028.trans (residual029.trans (residual030.trans ((show denote cursor031 = some 0 from rfl))))))))))))))))))))))))))))))))

end E1052Session3beb.Row740

namespace E1052H3Ced9.Remaining.Ordinary6637
open WitegForest WitegNumericInstructions WitegRejectedCover E1052Session3beb.Row740

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem position : ordinaryRows[130]? = some 6637 ∧
    ordinaryCells[130]? = some 0x7dae831eed1fae8fd7dfffd401d6bac01df51adadf5007daebbeafadadd75b7b001fabb5b800ed6d7aed69b6036ebbefbd4631f6d6ddf57edd5f7eac7fa3d5e8debbb58faeff5756e809d689d68fbf6badf5f7d6bb5beff5f580ed5bf57bf7ed75ebfeafaebed0077dd75b7f5f5affdd5b1befad1d6d1beaeec7adf6b7df75db41ddd6f77c7adf6b7df77f7dffefebffed7f6f7eef5ddeed1bdbf6ddef7bdf7fab40768eefb5f6fb6fab5b31 := by
  decide +kernel

theorem accepted : test .ordinary 6637 0x7dae831eed1fae8fd7dfffd401d6bac01df51adadf5007daebbeafadadd75b7b001fabb5b800ed6d7aed69b6036ebbefbd4631f6d6ddf57edd5f7eac7fa3d5e8debbb58faeff5756e809d689d68fbf6badf5f7d6bb5beff5f580ed5bf57bf7ed75ebfeafaebed0077dd75b7f5f5affdd5b1befad1d6d1beaeec7adf6b7df75db41ddd6f77c7adf6b7df77f7dffefebffed7f6f7eef5ddeed1bdbf6ddef7bdf7fab40768eefb5f6fb6fab5b31 = true := by
  apply H3ResidualF2f3.test_of_residual .ordinary 6637 0x7dae831eed1fae8fd7dfffd401d6bac01df51adadf5007daebbeafadadd75b7b001fabb5b800ed6d7aed69b6036ebbefbd4631f6d6ddf57edd5f7eac7fa3d5e8debbb58faeff5756e809d689d68fbf6badf5f7d6bb5beff5f580ed5bf57bf7ed75ebfeafaebed0077dd75b7f5f5affdd5b1befad1d6d1beaeec7adf6b7df75db41ddd6f77c7adf6b7df77f7dffefebffed7f6f7eef5ddeed1bdbf6ddef7bdf7fab40768eefb5f6fb6fab5b31
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · change H3ResidualF2f3.residual WitegSingleExceptions.filter
      (WitegRawTerminals.valueAt (makeConfig 6637 53 .ordinary).tailCap
        (WitegDyadicFast.fastTable 6637 53 cut))
      (makeConfig 6637 53 .ordinary)
      [(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)]
      (expand (cell >>> 7)) = some 0
    rw [expanded]
    exact complete

theorem closed : (searchMode 6637 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary6637
