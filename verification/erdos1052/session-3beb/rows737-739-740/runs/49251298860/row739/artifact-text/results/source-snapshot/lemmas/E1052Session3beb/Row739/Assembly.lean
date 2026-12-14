import lemmas.E1052Session3beb.Row739.Initial
import lemmas.E1052Session3beb.Row739.Segment000
import lemmas.E1052Session3beb.Row739.Segment001
import lemmas.E1052Session3beb.Row739.Segment002
import lemmas.E1052Session3beb.Row739.Segment003
import lemmas.E1052Session3beb.Row739.Segment004
import lemmas.E1052Session3beb.Row739.Segment005
import lemmas.E1052Session3beb.Row739.Segment006
import lemmas.E1052Session3beb.Row739.Segment007
import lemmas.E1052Session3beb.Row739.Segment008
import lemmas.E1052Session3beb.Row739.Segment009
import lemmas.E1052Session3beb.Row739.Segment010
import lemmas.E1052Session3beb.Row739.Segment011
import lemmas.E1052Session3beb.Row739.Segment012
import lemmas.E1052Session3beb.Row739.Segment013
import lemmas.E1052Session3beb.Row739.Segment014
import lemmas.E1052Session3beb.Row739.Segment015
import lemmas.E1052Session3beb.Row739.Segment016
import lemmas.E1052Session3beb.Row739.Segment017
import lemmas.E1052Session3beb.Row739.Segment018
import lemmas.E1052Session3beb.Row739.Segment019
import lemmas.E1052Session3beb.Row739.Segment020
import lemmas.E1052Session3beb.Row739.Segment021
import lemmas.E1052Session3beb.Row739.Segment022
import lemmas.E1052Session3beb.Row739.Segment023
import lemmas.E1052Session3beb.Row739.Segment024
import lemmas.E1052Session3beb.Row739.Segment025
import lemmas.E1052Session3beb.Row739.Segment026
import lemmas.E1052Session3beb.Row739.Segment027
import lemmas.E1052Session3beb.Row739.Segment028
import lemmas.E1052Session3beb.Row739.Segment029
import lemmas.E1052Session3beb.Row739.Segment030

/-! Exact original row739.
Original search/certificates: Witeg/d425/324f/ced9 and inherited contributors.
Residual composition/adapter: sess-20261211-2242-f2f3.
Literal segmentation: sess-20261214-0600-3beb.
-/

namespace E1052Session3beb.Row739
open WitegForest H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem complete : denote cursor000 = some 0 :=
  residual000.trans (residual001.trans (residual002.trans (residual003.trans (residual004.trans (residual005.trans (residual006.trans (residual007.trans (residual008.trans (residual009.trans (residual010.trans (residual011.trans (residual012.trans (residual013.trans (residual014.trans (residual015.trans (residual016.trans (residual017.trans (residual018.trans (residual019.trans (residual020.trans (residual021.trans (residual022.trans (residual023.trans (residual024.trans (residual025.trans (residual026.trans (residual027.trans (residual028.trans (residual029.trans (residual030.trans ((show denote cursor031 = some 0 from rfl))))))))))))))))))))))))))))))))

end E1052Session3beb.Row739

namespace E1052H3Ced9.Remaining.Ordinary23893
open WitegForest WitegNumericInstructions WitegRejectedCover E1052Session3beb.Row739

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem position : ordinaryRows[807]? = some 23893 ∧
    ordinaryCells[807]? = some 0x1f7daed77401b75bea36edfb5ff7fed6803adf5faaf68fd5ed1d775b5eebebeb5eb71d6ed3bb7ed1feffdffbff6bfeabeaed007dff5741d7ad7ddf576b5bfafad7feeadb7df5a3ada37fd7abbb7aeb8ef6bfed6fa8eae8faebd7af6ba0f401036a87bbef57d5b7078e7bf7addbeffa8003a1bb1c73bb7fd47dff7f47fdebb5ed7fd51eadbb7aeb8ef6bfed6faf7dbdf7edebfb5edefdf6f5ddeebdadd7b6fbdef7dfead01dafaefb6fab5b33 := by
  decide +kernel

theorem accepted : test .ordinary 23893 0x1f7daed77401b75bea36edfb5ff7fed6803adf5faaf68fd5ed1d775b5eebebeb5eb71d6ed3bb7ed1feffdffbff6bfeabeaed007dff5741d7ad7ddf576b5bfafad7feeadb7df5a3ada37fd7abbb7aeb8ef6bfed6fa8eae8faebd7af6ba0f401036a87bbef57d5b7078e7bf7addbeffa8003a1bb1c73bb7fd47dff7f47fdebb5ed7fd51eadbb7aeb8ef6bfed6faf7dbdf7edebfb5edefdf6f5ddeebdadd7b6fbdef7dfead01dafaefb6fab5b33 = true := by
  apply H3ResidualF2f3.test_of_residual .ordinary 23893 0x1f7daed77401b75bea36edfb5ff7fed6803adf5faaf68fd5ed1d775b5eebebeb5eb71d6ed3bb7ed1feffdffbff6bfeabeaed007dff5741d7ad7ddf576b5bfafad7feeadb7df5a3ada37fd7abbb7aeb8ef6bfed6fa8eae8faebd7af6ba0f401036a87bbef57d5b7078e7bf7addbeffa8003a1bb1c73bb7fd47dff7f47fdebb5ed7fd51eadbb7aeb8ef6bfed6faf7dbdf7edebfb5edefdf6f5ddeebdadd7b6fbdef7dfead01dafaefb6fab5b33
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · change H3ResidualF2f3.residual WitegSingleExceptions.filter
      (WitegRawTerminals.valueAt (makeConfig 23893 53 .ordinary).tailCap
        (WitegDyadicFast.fastTable 23893 53 cut))
      (makeConfig 23893 53 .ordinary)
      [(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)]
      (expand (cell >>> 7)) = some 0
    rw [expanded]
    exact complete

theorem closed : (searchMode 23893 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary23893
