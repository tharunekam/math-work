import FiveGoodPointFamily

open Polynomial

namespace BealCM.FiveFibre.GeometricOdd.GoodPointFamily
noncomputable section

/-- Transport an actual good point family along an actual coefficient-order
homomorphism over the original base ring. -/
def baseChange {R C D : Type*} [CommRing R] [CommRing C] [CommRing D]
    [Algebra R C] [Algebra R D]
    (P : R[X]) (inclusion : C →ₐ[R] D)
    (family : GoodPointFamily (P.map (algebraMap R C))) :
    GoodPointFamily (P.map (algebraMap R D)) := by
  have polynomial :
      (P.map (algebraMap R C)).map inclusion.toRingHom = P.map (algebraMap R D) := by
    rw [Polynomial.map_map]
    congr 1
    apply RingHom.ext
    intro r
    exact inclusion.commutes r
  exact
    { count := family.count
      abscissae := fun j => inclusion (family.abscissae j)
      ordinates := fun j => inclusion (family.ordinates j)
      onCurve := fun j => by
        have image := congrArg inclusion (family.onCurve j)
        simpa only [map_pow, ← eval₂_at_apply, ← eval_map, polynomial] using image
      ordinateUnit := fun j => (family.ordinateUnit j).map inclusion.toRingHom }

#print axioms baseChange

end
end BealCM.FiveFibre.GeometricOdd.GoodPointFamily
