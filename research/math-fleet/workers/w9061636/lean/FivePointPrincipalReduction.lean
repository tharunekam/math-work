import FiveGenericPowerDescent
import FivePointProductPairs
import FivePointProductBaseChange

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower OddPole

/-- A generic affine principal-power relation for an actual horizontal
point product extends to a genuine integral principal-power relation.
The monic conjugate projection excludes vertical components. -/
theorem horizontal_point_power_integral {R K ι : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [CharP (IsLocalRing.ResidueField R) 5] [Fintype ι]
    (P : R[X]) (monic : P.Monic) (degree : P.natDegree = 5)
    (model : P.map (IsLocalRing.residue R) = X ^ 5 - X)
    (u v : ι → R) (points : ∀ j, (v j) ^ 2 = P.eval (u j))
    (m : ℕ)
    (principal :
      ((∏ j, pointIdeal (P.map (algebraMap R K))
        (algebraMap R K (u j)) (algebraMap R K (v j))) ^ m).IsPrincipal) :
    ((∏ j, pointIdeal P (u j) (v j)) ^ m).IsPrincipal := by
  classical
  let PK := P.map (algebraMap R K)
  let I := ∏ j, pointIdeal P (u j) (v j)
  let H := ∏ j, X - C (u j)
  have horizontal : H.Monic :=
    monic_prod_of_monic Finset.univ (fun j => X - C (u j))
      (fun j _ => monic_X_sub_C _)
  have pair : I * I.map (starRingEnd (doubleCover P)) =
      Ideal.span {algebraMap R[X] (doubleCover P) H} :=
    point_product_conjugate_pair (IsLocalRing.residue R) P model u v points
  have : IsDomain (doubleCover PK) :=
    odd_chart_domain PK ((monic.natDegree_map (algebraMap R K)).trans degree)
  have nonzero : (∏ j, pointIdeal PK
      (algebraMap R K (u j)) (algebraMap R K (v j))) ≠ ⊥ :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => point_ideal_nonzero PK _ _)
  obtain ⟨z, generator⟩ := principal
  have z_nonzero : z ≠ 0 := by
    intro zero
    have impossible := pow_ne_zero m nonzero
    apply impossible
    rw [generator, zero]
    simp
  have generic : (I.map (doubleCoverMap (algebraMap R K) P PK rfl)) ^ m =
      Ideal.span {z} := by
    rw [point_product_basechange]
    exact generator
  obtain ⟨π, irreducible⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨g, _primitive, integral⟩ := horizontal_integral_power_generator
    π irreducible P H monic degree horizontal I
    (I.map (starRingEnd (doubleCover P))) pair m z z_nonzero generic
  exact ⟨g, integral⟩

/-- Genuine generic affine point-principal relations reduce to genuine
closed affine point-principal relations. -/
theorem horizontal_point_power_reduction {R K ι : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [CharP (IsLocalRing.ResidueField R) 5] [Fintype ι]
    (P : R[X]) (monic : P.Monic) (degree : P.natDegree = 5)
    (model : P.map (IsLocalRing.residue R) = X ^ 5 - X)
    (u v : ι → R) (points : ∀ j, (v j) ^ 2 = P.eval (u j))
    (m : ℕ)
    (principal :
      ((∏ j, pointIdeal (P.map (algebraMap R K))
        (algebraMap R K (u j)) (algebraMap R K (v j))) ^ m).IsPrincipal) :
    ((∏ j, pointIdeal (P.map (IsLocalRing.residue R))
      (IsLocalRing.residue R (u j)) (IsLocalRing.residue R (v j))) ^ m).IsPrincipal := by
  let I := ∏ j, pointIdeal P (u j) (v j)
  let q := IsLocalRing.residue R
  have : (I ^ m).IsPrincipal :=
    horizontal_point_power_integral P monic degree model u v points m principal
  have mapped : ((I ^ m).map (doubleCoverMap q P (P.map q) rfl)).IsPrincipal :=
    inferInstance
  simpa only [Ideal.map_pow, point_product_basechange] using mapped

#print axioms horizontal_point_power_integral
#print axioms horizontal_point_power_reduction

end
end BealCM.FiveFibre.GeometricOdd
