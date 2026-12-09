import FiveOrdinateOpenBaseChange
import FiveClosedOpenClasses

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower CommonOpen

theorem point_product_basechange {R S ι : Type*}
    [CommRing R] [CommRing S] [Fintype ι]
    (f : R →+* S) (P : R[X]) (Q : S[X]) (polynomial : P.map f = Q)
    (u v : ι → R) :
    (∏ j, pointIdeal P (u j) (v j)).map (doubleCoverMap f P Q polynomial) =
      ∏ j, pointIdeal Q (f (u j)) (f (v j)) := by
  change (Ideal.mapHom (doubleCoverMap f P Q polynomial))
    (∏ j, pointIdeal P (u j) (v j)) = _
  rw [map_prod]
  exact Finset.prod_congr rfl (fun j _ => point_ideal_basechange f P Q polynomial (u j) (v j))

/-- Actual ordinate-open point torsion survives every compatible
coefficient extension. -/
theorem point_product_ordinate_power_basechange {R S ι : Type*}
    [CommRing R] [CommRing S] [Fintype ι]
    (f : R →+* S) (P : R[X]) (Q : S[X]) (polynomial : P.map f = Q)
    (u v : ι → R) (m : ℕ)
    (principal :
      (((∏ j, pointIdeal P (u j) (v j)).map
        (algebraMap (doubleCover P) (Localization.Away (ycoord P)))) ^ m).IsPrincipal) :
    (((∏ j, pointIdeal Q (f (u j)) (f (v j))).map
      (algebraMap (doubleCover Q) (Localization.Away (ycoord Q)))) ^ m).IsPrincipal := by
  have result := ordinate_open_power_basechange f P Q polynomial
    (∏ j, pointIdeal P (u j) (v j)) m principal
  rw [point_product_basechange] at result
  exact result

/-- A principal power of a full affine point product survives the actual
coefficient base-change homomorphism. -/
theorem point_product_affine_power_basechange {R S ι : Type*}
    [CommRing R] [CommRing S] [Fintype ι]
    (f : R →+* S) (P : R[X]) (Q : S[X]) (polynomial : P.map f = Q)
    (u v : ι → R) (m : ℕ)
    (principal : ((∏ j, pointIdeal P (u j) (v j)) ^ m).IsPrincipal) :
    ((∏ j, pointIdeal Q (f (u j)) (f (v j))) ^ m).IsPrincipal := by
  let I := ∏ j, pointIdeal P (u j) (v j)
  have : (I ^ m).IsPrincipal := principal
  have mapped : ((I ^ m).map (doubleCoverMap f P Q polynomial)).IsPrincipal := inferInstance
  simpa only [Ideal.map_pow, point_product_basechange] using mapped

/-- A point product principal on the concrete closed common-open
subring is principal on the canonical ordinate localization of every
specified polynomial model reducing to that curve. -/
theorem closed_point_product_canonical_principal {R k ι : Type*}
    [CommRing R] [Field k] [Fintype ι]
    (q : R →+* k) (P : R[X]) (model : P.map q = X ^ 5 - X)
    (u v : ι → R)
    (principal :
      ((∏ j, pointIdeal (branchPolynomial (0 : k)) (q (u j)) (q (v j))).map
        (closedCurveMap k)).IsPrincipal) :
    ((∏ j, pointIdeal (P.map q) (q (u j)) (q (v j))).map
      (algebraMap (doubleCover (P.map q))
        (Localization.Away (ycoord (P.map q))))).IsPrincipal := by
  let Q := branchPolynomial (0 : k)
  let I := ∏ j, pointIdeal Q (q (u j)) (q (v j))
  have canonical := localized_principal_basechange
    (Aopen := closedOpen k) (Bopen := Localization.Away (ycoord Q))
    (RingHom.id (doubleCover Q)) (ycoord Q) I principal
  have same_polynomial : P.map q = Q := by
    simpa only [Q, branchPolynomial, add_zero] using model
  simpa only [Ideal.map_id, same_polynomial] using canonical

#print axioms point_product_basechange
#print axioms point_product_ordinate_power_basechange
#print axioms point_product_affine_power_basechange
#print axioms closed_point_product_canonical_principal

end
end BealCM.FiveFibre.GeometricOdd
