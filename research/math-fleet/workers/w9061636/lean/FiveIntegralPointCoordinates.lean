import FiveMoveNonintegralPoint
import FiveCharacteristicFiveBranches
import FiveIntegralSmoothCharts

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower

/-- An integral abscissa on the actual monic quadratic equation has an
integral ordinate over an integrally closed coefficient domain. -/
theorem integral_point_coordinates {R K : Type*}
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (P : R[X]) (x y : K) (point : y ^ 2 = (P.map (algebraMap R K)).eval x)
    (integral : IsLocalization.IsInteger R x) :
    ∃ u v : R, algebraMap R K u = x ∧ algebraMap R K v = y ∧
      v ^ 2 = P.eval u := by
  let f := algebraMap R K
  obtain ⟨u, hu⟩ := integral
  have square : y ^ 2 = f (P.eval u) := by
    rw [point, ← hu]
    rw [eval_map, eval₂_at_apply]
  obtain ⟨v, hv⟩ :=
    IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := R) (K := K)
      (x := y) (n := 2) (by decide) (by rw [square]; exact isIntegral_algebraMap)
  refine ⟨u, v, hu, hv, ?_⟩
  apply IsFractionRing.injective R K
  rw [map_pow, hv, square]

/-- The registered characteristic-five reduction supplies every
residual root and derivative needed to move a nonintegral point to
five actual integral branch-reducing sections. -/
theorem nonintegral_point_branch_sections {R K : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [CharP (IsLocalRing.ResidueField R) 5]
    (P : R[X]) (monic : P.Monic) (degree : P.natDegree = 5)
    (model : P.map (IsLocalRing.residue R) = X ^ 5 - X)
    (x y : K) (point : y ^ 2 = (P.map (algebraMap R K)).eval x)
    (outside : ¬ IsLocalization.IsInteger R x) :
    ∃ (U V : Fin 5 → R) (z : doubleCover (P.map (algebraMap R K))),
      (∀ j, (V j) ^ 2 = P.eval (U j)) ∧
      (∀ j, IsLocalRing.residue R (V j) = 0) ∧ z ≠ 0 ∧
      pointIdeal (P.map (algebraMap R K)) x y *
        (∏ j : Fin 5, pointIdeal (P.map (algebraMap R K))
          (algebraMap R K (U j)) (algebraMap R K (V j))) = Ideal.span {z} := by
  let k := IsLocalRing.ResidueField R
  let q := IsLocalRing.residue R
  let E : Fin 5 → k := fun j => (j.val : k)
  obtain ⟨_, distinct, factor⟩ := characteristic_five_branch_data k
  have roots (j : Fin 5) : (P.map q).eval (E j) = 0 := by
    rw [model, factor, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [E])
  have derivatives (j : Fin 5) : (P.map q).derivative.eval (E j) ≠ 0 := by
    rw [model, (reduced_derivatives (k := k)).1]
    simp
  have kernel : RingHom.ker q = IsLocalRing.maximalIdeal R := Ideal.mk_ker
  obtain ⟨U, V, z, points, reductions, nonzero, principal⟩ :=
    move_nonintegral_point q (IsLocalRing.residue_surjective (R := R))
      (IsLocalRing.maximalIdeal R) kernel P monic degree E distinct roots derivatives
      x y point outside
  exact ⟨U, V, z, points, fun j => (reductions j).2, nonzero, principal⟩

#print axioms integral_point_coordinates
#print axioms nonintegral_point_branch_sections

end
end BealCM.FiveFibre.GeometricOdd
