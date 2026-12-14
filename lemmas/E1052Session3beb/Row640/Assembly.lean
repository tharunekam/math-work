import lemmas.E1052Session3beb.Row640.Initial
import lemmas.E1052Session3beb.Row640.Segment000
import lemmas.E1052Session3beb.Row640.Segment001
import lemmas.E1052Session3beb.Row640.Segment002
import lemmas.E1052Session3beb.Row640.Segment003
import lemmas.E1052Session3beb.Row640.Segment004
import lemmas.E1052Session3beb.Row640.Segment005
import lemmas.E1052Session3beb.Row640.Segment006
import lemmas.E1052Session3beb.Row640.Segment007
import lemmas.E1052Session3beb.Row640.Segment008
import lemmas.E1052Session3beb.Row640.Segment009
import lemmas.E1052Session3beb.Row640.Segment010
import lemmas.E1052Session3beb.Row640.Segment011
import lemmas.E1052Session3beb.Row640.Segment012
import lemmas.E1052Session3beb.Row640.Segment013
import lemmas.E1052Session3beb.Row640.Segment014
import lemmas.E1052Session3beb.Row640.Segment015
import lemmas.E1052Session3beb.Row640.Segment016
import lemmas.E1052Session3beb.Row640.Segment017
import lemmas.E1052Session3beb.Row640.Segment018
import lemmas.E1052Session3beb.Row640.Segment019

/-! Exact original row640.
Original search/certificates: Witeg/d425/324f/ced9 and inherited contributors.
Residual composition/adapter: sess-20261211-2242-f2f3.
Literal segmentation: sess-20261214-0600-3beb.
-/

namespace E1052Session3beb.Row640
open WitegForest H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem complete : denote cursor000 = some 0 :=
  residual000.trans (residual001.trans (residual002.trans (residual003.trans (residual004.trans (residual005.trans (residual006.trans (residual007.trans (residual008.trans (residual009.trans (residual010.trans (residual011.trans (residual012.trans (residual013.trans (residual014.trans (residual015.trans (residual016.trans (residual017.trans (residual018.trans (residual019.trans ((show denote cursor020 = some 0 from rfl)))))))))))))))))))))

end E1052Session3beb.Row640

namespace E1052H3Ced9.Remaining.Ordinary21841
open WitegForest WitegNumericInstructions WitegRejectedCover E1052Session3beb.Row640

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem position : ordinaryRows[727]? = some 21841 ∧
    ordinaryCells[727]? = some 0x3b5c00000741b75880010278ff7fd401e8ffff7fffdff7fd4eaebd7d7befaffffbfffeea0fb683bb5f6f7d5f6d7df5aea0c0d80dbed41de8eeb6fdbf6edbb7faffb57575baf7d683ad75d7dbedfb7aeeb5bdbeddfb7bfeaebdb5d46fbfd7abbb7df7d7aeef77bdf568ed7db6b5b34 := by
  decide +kernel

theorem accepted : test .ordinary 21841 0x3b5c00000741b75880010278ff7fd401e8ffff7fffdff7fd4eaebd7d7befaffffbfffeea0fb683bb5f6f7d5f6d7df5aea0c0d80dbed41de8eeb6fdbf6edbb7faffb57575baf7d683ad75d7dbedfb7aeeb5bdbeddfb7bfeaebdb5d46fbfd7abbb7df7d7aeef77bdf568ed7db6b5b34 = true := by
  apply H3ResidualF2f3.test_of_residual .ordinary 21841 0x3b5c00000741b75880010278ff7fd401e8ffff7fffdff7fd4eaebd7d7befaffffbfffeea0fb683bb5f6f7d5f6d7df5aea0c0d80dbed41de8eeb6fdbf6edbb7faffb57575baf7d683ad75d7dbedfb7aeeb5bdbeddfb7bfeaebdb5d46fbfd7abbb7df7d7aeef77bdf568ed7db6b5b34
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · change H3ResidualF2f3.residual WitegSingleExceptions.filter
      (WitegRawTerminals.valueAt (makeConfig 21841 53 .ordinary).tailCap
        (WitegDyadicFast.fastTable 21841 53 cut))
      (makeConfig 21841 53 .ordinary)
      [(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)]
      (expand (cell >>> 7)) = some 0
    rw [expanded]
    exact complete

theorem closed : (searchMode 21841 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary21841
