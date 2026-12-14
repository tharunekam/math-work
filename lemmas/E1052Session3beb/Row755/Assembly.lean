import lemmas.E1052Session3beb.Row755.Initial
import lemmas.E1052Session3beb.Row755.Segment000
import lemmas.E1052Session3beb.Row755.Segment001
import lemmas.E1052Session3beb.Row755.Segment002
import lemmas.E1052Session3beb.Row755.Segment003
import lemmas.E1052Session3beb.Row755.Segment004
import lemmas.E1052Session3beb.Row755.Segment005
import lemmas.E1052Session3beb.Row755.Segment006
import lemmas.E1052Session3beb.Row755.Segment007
import lemmas.E1052Session3beb.Row755.Segment008
import lemmas.E1052Session3beb.Row755.Segment009
import lemmas.E1052Session3beb.Row755.Segment010
import lemmas.E1052Session3beb.Row755.Segment011
import lemmas.E1052Session3beb.Row755.Segment012
import lemmas.E1052Session3beb.Row755.Segment013
import lemmas.E1052Session3beb.Row755.Segment014
import lemmas.E1052Session3beb.Row755.Segment015
import lemmas.E1052Session3beb.Row755.Segment016
import lemmas.E1052Session3beb.Row755.Segment017
import lemmas.E1052Session3beb.Row755.Segment018
import lemmas.E1052Session3beb.Row755.Segment019
import lemmas.E1052Session3beb.Row755.Segment020
import lemmas.E1052Session3beb.Row755.Segment021
import lemmas.E1052Session3beb.Row755.Segment022
import lemmas.E1052Session3beb.Row755.Segment023
import lemmas.E1052Session3beb.Row755.Segment024
import lemmas.E1052Session3beb.Row755.Segment025
import lemmas.E1052Session3beb.Row755.Segment026
import lemmas.E1052Session3beb.Row755.Segment027
import lemmas.E1052Session3beb.Row755.Segment028
import lemmas.E1052Session3beb.Row755.Segment029
import lemmas.E1052Session3beb.Row755.Segment030
import lemmas.E1052Session3beb.Row755.Segment031
import lemmas.E1052Session3beb.Row755.Segment032
import lemmas.E1052Session3beb.Row755.Segment033

/-! Exact original row755.
Original search/certificates: Witeg/d425/324f/ced9 and inherited contributors.
Residual composition/adapter: sess-20261211-2242-f2f3.
Literal segmentation: sess-20261214-0600-3beb.
-/

namespace E1052Session3beb.Row755
open WitegForest H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem complete : denote cursor000 = some 0 :=
  residual000.trans (residual001.trans (residual002.trans (residual003.trans (residual004.trans (residual005.trans (residual006.trans (residual007.trans (residual008.trans (residual009.trans (residual010.trans (residual011.trans (residual012.trans (residual013.trans (residual014.trans (residual015.trans (residual016.trans (residual017.trans (residual018.trans (residual019.trans (residual020.trans (residual021.trans (residual022.trans (residual023.trans (residual024.trans (residual025.trans (residual026.trans (residual027.trans (residual028.trans (residual029.trans (residual030.trans (residual031.trans (residual032.trans (residual033.trans ((show denote cursor034 = some 0 from rfl)))))))))))))))))))))))))))))))))))

end E1052Session3beb.Row755

namespace E1052H3Ced9.Remaining.Ordinary4337
open WitegForest WitegNumericInstructions WitegRejectedCover E1052Session3beb.Row755

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem position : ordinaryRows[52]? = some 4337 ∧
    ordinaryCells[52]? = some 0x3aeeadd475d5ba8f460dfd77adf6d6f51fd7ff568030db5d1f7ffd5d4777d4006fadfddd75ff7ffea26ef5ea0ea3d7d407dbee8e8dfffd5abefabd5ef777d4006fb56fdd01df40747aed751bfbfaffed75dd7f6feb5fbf55fbf7ed5af5f5007df575b75ad6b5ebfed5b60eb77501d6d183aeb7daeac49d6b5aec1deb5f56b838fabeb5afabb777b7a003afabb6bad77aeba35defebfbfa03abeaeb7afebfadfff7f7ffdbeefedfefa0dda6f7def7fdbfef5683b1b475deedb7d7dab5b37 := by
  decide +kernel

theorem accepted : test .ordinary 4337 0x3aeeadd475d5ba8f460dfd77adf6d6f51fd7ff568030db5d1f7ffd5d4777d4006fadfddd75ff7ffea26ef5ea0ea3d7d407dbee8e8dfffd5abefabd5ef777d4006fb56fdd01df40747aed751bfbfaffed75dd7f6feb5fbf55fbf7ed5af5f5007df575b75ad6b5ebfed5b60eb77501d6d183aeb7daeac49d6b5aec1deb5f56b838fabeb5afabb777b7a003afabb6bad77aeba35defebfbfa03abeaeb7afebfadfff7f7ffdbeefedfefa0dda6f7def7fdbfef5683b1b475deedb7d7dab5b37 = true := by
  apply H3ResidualF2f3.test_of_residual .ordinary 4337 0x3aeeadd475d5ba8f460dfd77adf6d6f51fd7ff568030db5d1f7ffd5d4777d4006fadfddd75ff7ffea26ef5ea0ea3d7d407dbee8e8dfffd5abefabd5ef777d4006fb56fdd01df40747aed751bfbfaffed75dd7f6feb5fbf55fbf7ed5af5f5007df575b75ad6b5ebfed5b60eb77501d6d183aeb7daeac49d6b5aec1deb5f56b838fabeb5afabb777b7a003afabb6bad77aeba35defebfbfa03abeaeb7afebfadfff7f7ffdbeefedfefa0dda6f7def7fdbfef5683b1b475deedb7d7dab5b37
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · change H3ResidualF2f3.residual WitegSingleExceptions.filter
      (WitegRawTerminals.valueAt (makeConfig 4337 53 .ordinary).tailCap
        (WitegDyadicFast.fastTable 4337 53 cut))
      (makeConfig 4337 53 .ordinary)
      [(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)]
      (expand (cell >>> 7)) = some 0
    rw [expanded]
    exact complete

theorem closed : (searchMode 4337 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary4337
