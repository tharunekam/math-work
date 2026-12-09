import FivePointProductClasses
import FivePointPrincipalReduction

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower

/-- Reduction of horizontal point representatives respects equality
of their actual generic affine ideal classes. -/
theorem horizontal_point_class_eq_reduces {R K ι ι' : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [CharP (IsLocalRing.ResidueField R) 5] [Fintype ι] [Fintype ι']
    (P : R[X]) (monic : P.Monic) (degree : P.natDegree = 5)
    (model : P.map (IsLocalRing.residue R) = X ^ 5 - X)
    [IsDedekindDomain (doubleCover (P.map (algebraMap R K)))]
    [IsDedekindDomain (doubleCover (P.map (IsLocalRing.residue R)))]
    (u v : ι → R) (points : ∀ j, (v j) ^ 2 = P.eval (u j))
    (u' v' : ι' → R) (points' : ∀ j, (v' j) ^ 2 = P.eval (u' j))
    (same :
      pointProductClass (P.map (algebraMap R K))
        (fun j => algebraMap R K (u j)) (fun j => algebraMap R K (v j)) =
      pointProductClass (P.map (algebraMap R K))
        (fun j => algebraMap R K (u' j)) (fun j => algebraMap R K (v' j))) :
    pointProductClass (P.map (IsLocalRing.residue R))
      (fun j => IsLocalRing.residue R (u j)) (fun j => IsLocalRing.residue R (v j)) =
    pointProductClass (P.map (IsLocalRing.residue R))
      (fun j => IsLocalRing.residue R (u' j)) (fun j => IsLocalRing.residue R (v' j)) := by
  classical
  let U : ι ⊕ ι' → R := Sum.elim u u'
  let V : ι ⊕ ι' → R := Sum.elim v (fun j => -v' j)
  have combined_points (j : ι ⊕ ι') : (V j) ^ 2 = P.eval (U j) := by
    cases j with
    | inl j => exact points j
    | inr j => simpa only [V, U, Sum.elim_inr, neg_sq] using points' j
  have combine {k : Type*} [Field k] (f : R →+* k)
      [IsDedekindDomain (doubleCover (P.map f))] :
      pointProductClass (P.map f) (fun j => f (U j)) (fun j => f (V j)) =
        pointProductClass (P.map f) (fun j => f (u j)) (fun j => f (v j)) *
        pointProductClass (P.map f) (fun j => f (u' j)) (fun j => f (-v' j)) := by
    have abscissae :
        (fun j => f (U j)) = Sum.elim (fun j => f (u j)) (fun j => f (u' j)) := by
      funext j
      cases j <;> rfl
    have ordinates :
        (fun j => f (V j)) = Sum.elim (fun j => f (v j)) (fun j => f (-v' j)) := by
      funext j
      cases j <;> rfl
    rw [abscissae, ordinates]
    exact point_product_class_mul _ _ _ _ _
  have paired {k : Type*} [Field k] (f : R →+* k)
      [IsDedekindDomain (doubleCover (P.map f))] :
      pointProductClass (P.map f) (fun j => f (u' j)) (fun j => f (v' j)) *
        pointProductClass (P.map f) (fun j => f (u' j)) (fun j => f (-v' j)) = 1 := by
    rw [← point_product_class_mul]
    apply (point_product_class_one_iff _ _ _).mpr
    refine ⟨algebraMap k[X] (doubleCover (P.map f))
      (∏ j : ι', X - C (f (u' j))), ?_⟩
    rw [Fintype.prod_sum_type]
    exact point_product_opposite_pair_basechange
      (IsLocalRing.residue R) f P model u' v' points'
  have generic_one :
      pointProductClass (P.map (algebraMap R K))
        (fun j => algebraMap R K (U j)) (fun j => algebraMap R K (V j)) = 1 := by
    rw [combine, same]
    exact paired (algebraMap R K)
  have generic_principal := (point_product_class_one_iff
    (P.map (algebraMap R K))
    (fun j => algebraMap R K (U j)) (fun j => algebraMap R K (V j))).mp generic_one
  have closed_power := horizontal_point_power_reduction P monic degree model
    U V combined_points 1 (by simpa only [pow_one] using generic_principal)
  have closed_one :
      pointProductClass (P.map (IsLocalRing.residue R))
        (fun j => IsLocalRing.residue R (U j))
        (fun j => IsLocalRing.residue R (V j)) = 1 :=
    (point_product_class_one_iff _ _ _).mpr (by simpa only [pow_one] using closed_power)
  rw [combine] at closed_one
  exact mul_right_cancel (closed_one.trans (paired (IsLocalRing.residue R)).symm)

/-- The actual generic torsion relation on horizontal classes reduces
with the same exponent. -/
theorem horizontal_point_class_power_reduces {R K ι : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [CharP (IsLocalRing.ResidueField R) 5] [Fintype ι]
    (P : R[X]) (monic : P.Monic) (degree : P.natDegree = 5)
    (model : P.map (IsLocalRing.residue R) = X ^ 5 - X)
    [IsDedekindDomain (doubleCover (P.map (algebraMap R K)))]
    [IsDedekindDomain (doubleCover (P.map (IsLocalRing.residue R)))]
    (u v : ι → R) (points : ∀ j, (v j) ^ 2 = P.eval (u j))
    (m : ℕ)
    (torsion :
      (pointProductClass (P.map (algebraMap R K))
        (fun j => algebraMap R K (u j)) (fun j => algebraMap R K (v j))) ^ m = 1) :
    (pointProductClass (P.map (IsLocalRing.residue R))
      (fun j => IsLocalRing.residue R (u j)) (fun j => IsLocalRing.residue R (v j))) ^ m = 1 := by
  apply (point_product_class_power_iff _ _ _ m).mpr
  exact horizontal_point_power_reduction P monic degree model u v points m
    ((point_product_class_power_iff _ _ _ m).mp torsion)

#print axioms horizontal_point_class_eq_reduces
#print axioms horizontal_point_class_power_reduces

end
end BealCM.FiveFibre.GeometricOdd
