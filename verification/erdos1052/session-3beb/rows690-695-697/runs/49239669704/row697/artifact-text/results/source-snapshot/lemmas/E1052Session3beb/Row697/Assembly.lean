import lemmas.E1052Session3beb.Row697.Initial
import lemmas.E1052Session3beb.Row697.Segment000
import lemmas.E1052Session3beb.Row697.Segment001
import lemmas.E1052Session3beb.Row697.Segment002
import lemmas.E1052Session3beb.Row697.Segment003
import lemmas.E1052Session3beb.Row697.Segment004
import lemmas.E1052Session3beb.Row697.Segment005
import lemmas.E1052Session3beb.Row697.Segment006
import lemmas.E1052Session3beb.Row697.Segment007
import lemmas.E1052Session3beb.Row697.Segment008
import lemmas.E1052Session3beb.Row697.Segment009
import lemmas.E1052Session3beb.Row697.Segment010
import lemmas.E1052Session3beb.Row697.Segment011
import lemmas.E1052Session3beb.Row697.Segment012
import lemmas.E1052Session3beb.Row697.Segment013
import lemmas.E1052Session3beb.Row697.Segment014
import lemmas.E1052Session3beb.Row697.Segment015
import lemmas.E1052Session3beb.Row697.Segment016
import lemmas.E1052Session3beb.Row697.Segment017
import lemmas.E1052Session3beb.Row697.Segment018
import lemmas.E1052Session3beb.Row697.Segment019
import lemmas.E1052Session3beb.Row697.Segment020
import lemmas.E1052Session3beb.Row697.Segment021
import lemmas.E1052Session3beb.Row697.Segment022
import lemmas.E1052Session3beb.Row697.Segment023
import lemmas.E1052Session3beb.Row697.Segment024

/-! Exact original row697.
Original search/certificates: Witeg/d425/324f/ced9 and inherited contributors.
Residual composition/adapter: sess-20261211-2242-f2f3.
Literal segmentation: sess-20261214-0600-3beb.
-/

namespace E1052Session3beb.Row697
open WitegForest H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem complete : denote cursor000 = some 0 :=
  residual000.trans (residual001.trans (residual002.trans (residual003.trans (residual004.trans (residual005.trans (residual006.trans (residual007.trans (residual008.trans (residual009.trans (residual010.trans (residual011.trans (residual012.trans (residual013.trans (residual014.trans (residual015.trans (residual016.trans (residual017.trans (residual018.trans (residual019.trans (residual020.trans (residual021.trans (residual022.trans (residual023.trans (residual024.trans ((show denote cursor025 = some 0 from rfl))))))))))))))))))))))))))

end E1052Session3beb.Row697

namespace E1052H3Ced9.Remaining.Ordinary12689
open WitegForest WitegNumericInstructions WitegRejectedCover E1052Session3beb.Row697

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem position : ordinaryRows[359]? = some 12689 ∧
    ordinaryCells[359]? = some 0x1eb6bb1dafbdbeac01d75ff5ed776d7fdfff51f57ebb7d5daebbf7777eefbf5df7dfeaf56ee803a000277740741baddfe021c19eff8ff7fdff5746baba3b5de3bc0768f7d5f7fabad800faeb7df68813c7faa7afbeaed4f5f6bbafaba03f5ff7fdd5d75bb41fdaed6d1b7b7aef7d5bdeb7defedbbdf7aeef7bdbefdefbfd5a0307afb5adfb6fab5b2c := by
  decide +kernel

theorem accepted : test .ordinary 12689 0x1eb6bb1dafbdbeac01d75ff5ed776d7fdfff51f57ebb7d5daebbf7777eefbf5df7dfeaf56ee803a000277740741baddfe021c19eff8ff7fdff5746baba3b5de3bc0768f7d5f7fabad800faeb7df68813c7faa7afbeaed4f5f6bbafaba03f5ff7fdd5d75bb41fdaed6d1b7b7aef7d5bdeb7defedbbdf7aeef7bdbefdefbfd5a0307afb5adfb6fab5b2c = true := by
  apply H3ResidualF2f3.test_of_residual .ordinary 12689 0x1eb6bb1dafbdbeac01d75ff5ed776d7fdfff51f57ebb7d5daebbf7777eefbf5df7dfeaf56ee803a000277740741baddfe021c19eff8ff7fdff5746baba3b5de3bc0768f7d5f7fabad800faeb7df68813c7faa7afbeaed4f5f6bbafaba03f5ff7fdd5d75bb41fdaed6d1b7b7aef7d5bdeb7defedbbdf7aeef7bdbefdefbfd5a0307afb5adfb6fab5b2c
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · change H3ResidualF2f3.residual WitegSingleExceptions.filter
      (WitegRawTerminals.valueAt (makeConfig 12689 53 .ordinary).tailCap
        (WitegDyadicFast.fastTable 12689 53 cut))
      (makeConfig 12689 53 .ordinary)
      [(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)]
      (expand (cell >>> 7)) = some 0
    rw [expanded]
    exact complete

theorem closed : (searchMode 12689 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary12689
