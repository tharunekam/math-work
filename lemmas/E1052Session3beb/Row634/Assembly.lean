import lemmas.E1052Session3beb.Row634.Initial
import lemmas.E1052Session3beb.Row634.Segment000
import lemmas.E1052Session3beb.Row634.Segment001
import lemmas.E1052Session3beb.Row634.Segment002
import lemmas.E1052Session3beb.Row634.Segment003
import lemmas.E1052Session3beb.Row634.Segment004
import lemmas.E1052Session3beb.Row634.Segment005
import lemmas.E1052Session3beb.Row634.Segment006
import lemmas.E1052Session3beb.Row634.Segment007
import lemmas.E1052Session3beb.Row634.Segment008
import lemmas.E1052Session3beb.Row634.Segment009
import lemmas.E1052Session3beb.Row634.Segment010
import lemmas.E1052Session3beb.Row634.Segment011
import lemmas.E1052Session3beb.Row634.Segment012
import lemmas.E1052Session3beb.Row634.Segment013
import lemmas.E1052Session3beb.Row634.Segment014
import lemmas.E1052Session3beb.Row634.Segment015
import lemmas.E1052Session3beb.Row634.Segment016
import lemmas.E1052Session3beb.Row634.Segment017
import lemmas.E1052Session3beb.Row634.Segment018
import lemmas.E1052Session3beb.Row634.Segment019

/-! Exact original row634.
Original search/certificates: Witeg/d425/324f/ced9 and inherited contributors.
Residual composition/adapter: sess-20261211-2242-f2f3.
Literal segmentation: sess-20261214-0600-3beb.
-/

namespace E1052Session3beb.Row634
open WitegForest H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem complete : denote cursor000 = some 0 :=
  residual000.trans (residual001.trans (residual002.trans (residual003.trans (residual004.trans (residual005.trans (residual006.trans (residual007.trans (residual008.trans (residual009.trans (residual010.trans (residual011.trans (residual012.trans (residual013.trans (residual014.trans (residual015.trans (residual016.trans (residual017.trans (residual018.trans (residual019.trans ((show denote cursor020 = some 0 from rfl)))))))))))))))))))))

end E1052Session3beb.Row634

namespace E1052H3Ced9.Remaining.Ordinary2833
open WitegForest WitegNumericInstructions WitegRejectedCover E1052Session3beb.Row634

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem position : ordinaryRows[7]? = some 2833 ∧
    ordinaryCells[7]? = some 0x78000e360ed7eb6d77f7dff50006f41dbbaba3eb475fd1dbda275e803b5aed6776beffaef7fd75df7d77ba3adf5bb7bbdf57d5f7f75074075d075db7fd5d6bfeffffbffff55deeaeb7683bfd7feb7df7feff5ffff7fffdbfffebd5bbadf51b7b7bd777bef7d5a37db6b5b33 := by
  decide +kernel

theorem accepted : test .ordinary 2833 0x78000e360ed7eb6d77f7dff50006f41dbbaba3eb475fd1dbda275e803b5aed6776beffaef7fd75df7d77ba3adf5bb7bbdf57d5f7f75074075d075db7fd5d6bfeffffbffff55deeaeb7683bfd7feb7df7feff5ffff7fffdbfffebd5bbadf51b7b7bd777bef7d5a37db6b5b33 = true := by
  apply H3ResidualF2f3.test_of_residual .ordinary 2833 0x78000e360ed7eb6d77f7dff50006f41dbbaba3eb475fd1dbda275e803b5aed6776beffaef7fd75df7d77ba3adf5bb7bbdf57d5f7f75074075d075db7fd5d6bfeffffbffff55deeaeb7683bfd7feb7df7feff5ffff7fffdbfffebd5bbadf51b7b7bd777bef7d5a37db6b5b33
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · change H3ResidualF2f3.residual WitegSingleExceptions.filter
      (WitegRawTerminals.valueAt (makeConfig 2833 53 .ordinary).tailCap
        (WitegDyadicFast.fastTable 2833 53 cut))
      (makeConfig 2833 53 .ordinary)
      [(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)]
      (expand (cell >>> 7)) = some 0
    rw [expanded]
    exact complete

theorem closed : (searchMode 2833 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary2833
