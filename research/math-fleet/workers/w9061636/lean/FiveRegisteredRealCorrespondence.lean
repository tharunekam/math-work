import FiveRegisteredSextic
import FiveRealCorrespondencePolynomials

namespace BealCM.FiveFibre.IntegralTower
open BealCM.RealCorrespondence

theorem sextic_frey_value {R : Type*} [CommRing R] (k y s : R) :
    (sextic k (-12 * y)).eval s = freyValue (5 * k) y s := by
  rw [sextic_eval]
  dsimp [freyValue]
  ring

/-- The explicit second projection stays on the exact registered sextic. -/
theorem registered_correspondence_point {K : Type*} [Field K]
    (k y r s v z : K)
    (two : (2 : K) ≠ 0)
    (square_root : r ^ 2 = 5)
    (point : v ^ 2 = (sextic k (-12 * y)).eval s)
    (relation : correspondence (5 * k) r s v z = 0)
    (abscissa_nonzero : s ≠ 0)
    (denominator_nonzero : ordinateDenominator (5 * k) r s v z ≠ 0) :
    (secondOrdinate (5 * k) y r s v z) ^ 2 = (sextic k (-12 * y)).eval z := by
  rw [sextic_frey_value]
  apply second_ordinate_on_curve (5 * k) y r s v z two square_root
  · simpa only [sextic_frey_value] using point
  · exact relation
  · exact abscissa_nonzero
  · exact denominator_nonzero

/-- Every coefficient-field automorphism fixing the chosen square root
commutes with this explicit rational projection on signed Frey parameters. -/
theorem registered_correspondence_equivariant {K : Type*} [Field K]
    (y k : ℤ) (r : K) (σ : K ≃+* K) (fixed : σ r = r)
    (s v z : K) :
    σ (secondOrdinate (5 * (k : K)) (y : K) r s v z) =
      secondOrdinate (5 * (k : K)) (y : K) r (σ s) (σ v) (σ z) := by
  simpa [fixed] using
    second_ordinate_naturality σ.toRingHom (5 * (k : K)) (y : K) r s v z

#print axioms sextic_frey_value
#print axioms registered_correspondence_point
#print axioms registered_correspondence_equivariant

end BealCM.FiveFibre.IntegralTower
