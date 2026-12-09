import FiveDoubleCoverHomExt
import FiveIntegralPointIdeals

open Polynomial
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower

theorem double_cover_map_injective {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (injective : Function.Injective f)
    (P : R[X]) (Q : S[X]) (polynomial : P.map f = Q) :
    Function.Injective (doubleCoverMap f P Q polynomial) := by
  intro z w equality
  apply QuadraticAlgebra.ext
  · exact Polynomial.map_injective f injective (congrArg QuadraticAlgebra.re equality)
  · exact Polynomial.map_injective f injective (congrArg QuadraticAlgebra.im equality)

/-- The actual quadratic coefficient changes compose through the
specified polynomial identities. -/
theorem double_cover_map_comp {R S T : Type*}
    [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T)
    (P : R[X]) (Q : S[X]) (U : T[X])
    (first : P.map f = Q) (second : Q.map g = U) :
    (doubleCoverMap g Q U second).comp (doubleCoverMap f P Q first) =
      doubleCoverMap (g.comp f) P U
        (by rw [← Polynomial.map_map, first, second]) := by
  apply RingHom.ext
  intro z
  apply QuadraticAlgebra.ext <;> simp [doubleCoverMap, Polynomial.map_map]

#print axioms double_cover_map_injective
#print axioms double_cover_map_comp

end
end BealCM.FiveFibre.GeometricOdd
