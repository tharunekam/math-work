import FleetHelpers.FourCoverC63Group000
import FleetHelpers.WeakBipartiteFourDensity

namespace FleetHelpers.FourCoverGround
open Finset CopositiveFaces FourCoverProgram WeakBipartiteFour WeakBipartiteSampling

theorem verified : nonnegative matrix univ := complete C07667

theorem upper {I J : Type*} [Fintype I] [Fintype J] (P : Law I) (Q : Law J)
    (A : I→I→J→Bool) (B : I→J→J→Bool) (free : squareFree A B)
    (a b : ℝ) (an : 0≤a) (bn : 0≤b) (ba : b≤a) (unit : a+b=1) :
    3*a*b*(a*meanA P Q A+b*meanB P Q B)≤(5*Real.sqrt 7-7)/12 :=
  WeakBipartiteFourDensity.upper verified P Q A B free a b an bn ba unit

end FleetHelpers.FourCoverGround
