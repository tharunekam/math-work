import FiveCorrespondenceIrreducible
import FiveRegisteredRealCorrespondence

open Polynomial

namespace BealCM.FiveFibre.IntegralTower
noncomputable section
open BealCM.RealCorrespondence GeometricOdd

theorem registered_frey_polynomial {K : Type*} [Field K] (k y : K) :
    sextic k (-12 * y) = freyValue (C (5 * k)) (C y) X := by
  dsimp [sextic, freyValue]
  simp only [map_mul, map_neg, map_pow, map_ofNat]
  ring

/-- The quadratic correspondence is irreducible over the exact
registered sextic function field whenever its nonzero parameter is used. -/
theorem registered_correspondence_irreducible
    {K : Type*} [Field K] [CharZero K]
    (k y r : K) (parameter_nonzero : k ≠ 0) (square_root : r ^ 2 = 5)
    [IsDomain (doubleCover (sextic k (-12 * y)))]
    {F : Type*} [Field F] [Algebra (doubleCover (sextic k (-12 * y))) F]
    [IsFractionRing (doubleCover (sextic k (-12 * y))) F] :
    let P := sextic k (-12 * y)
    let j := algebraMap (doubleCover P) F
    let s := j (xcoord P)
    let v := j (ycoord P)
    let A := j (scalar P (5 * k))
    let root := j (scalar P r)
    Irreducible
      (C (4 * s ^ 2) * X ^ 2 +
        C (-(root + 1) * v + (root - 3) * s ^ 3 + (root + 5) * A) * X +
        C ((root - 1) * s * v + (root - 1) * s ^ 4 + (3 * root + 5) * A * s)) :=
  frey_function_correspondence_irreducible (sextic k (-12 * y))
    (5 * k) y r (registered_frey_polynomial k y) square_root
      (mul_ne_zero (by norm_num) parameter_nonzero)

#print axioms registered_frey_polynomial
#print axioms registered_correspondence_irreducible

end
end BealCM.FiveFibre.IntegralTower
