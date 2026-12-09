import FiveCommonOpenTorsionSpecialization
import FivePointProductPairs
import FiveOrdinateOpenBaseChange
import FiveCharacteristicFiveBranches
import FiveGenericCommonOpenDedekind

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower CommonOpen OddPole

/-- A horizontal point product of odd order prime to the residue
characteristic is principal on the generic ordinate open whenever its
actual closed ordinate-open restriction is principal. All uniformizer,
branch, horizontal-pair and localization data are derived here. -/
theorem point_product_torsion_kernel {R K ι : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [CharP (IsLocalRing.ResidueField R) 5] [Fintype ι]
    (P : R[X]) (monic : P.Monic) (degree : P.natDegree = 5)
    (model : P.map (IsLocalRing.residue R) = X ^ 5 - X)
    (roots : Fin 5 → R) (factor : P = ∏ j : Fin 5, X - C (roots j))
    (u v : ι → R) (points : ∀ j, (v j) ^ 2 = P.eval (u j))
    (m : ℕ) (order_unit : IsUnit (m + 1 : R)) (odd : Odd (m + 1))
    (power :
      (((∏ j, pointIdeal (P.map (algebraMap R K))
        (algebraMap R K (u j)) (algebraMap R K (v j))).map
          (algebraMap (doubleCover (P.map (algebraMap R K)))
            (Localization.Away (ycoord (P.map (algebraMap R K)))))) ^ (m + 1)).IsPrincipal)
    (closed :
      ((∏ j, pointIdeal (P.map (IsLocalRing.residue R))
        (IsLocalRing.residue R (u j)) (IsLocalRing.residue R (v j))).map
          (algebraMap (doubleCover (P.map (IsLocalRing.residue R)))
            (Localization.Away (ycoord (P.map (IsLocalRing.residue R)))))).IsPrincipal) :
    ((∏ j, pointIdeal (P.map (algebraMap R K))
      (algebraMap R K (u j)) (algebraMap R K (v j))).map
        (algebraMap (doubleCover (P.map (algebraMap R K)))
          (Localization.Away (ycoord (P.map (algebraMap R K)))))).IsPrincipal := by
  classical
  obtain ⟨π, irreducible⟩ := IsDiscreteValuationRing.exists_irreducible R
  let J := Ideal.span ({π} : Set R)
  let κ := R ⧸ J
  let q := Ideal.Quotient.mk J
  have : J.IsMaximal := by
    dsimp [J]
    rw [← irreducible.maximalIdeal_eq]
    infer_instance
  let : Field κ := Ideal.Quotient.field J
  have : CharP κ 5 := by
    dsimp [κ, J]
    rw [← irreducible.maximalIdeal_eq]
    infer_instance
  have : IsAdicComplete J R := by
    dsimp [J]
    rw [← irreducible.maximalIdeal_eq]
    infer_instance
  have model_closed : P.map q = X ^ 5 - X := by
    simpa only [q, J, ← irreducible.maximalIdeal_eq] using model
  have closed' :
      ((∏ j, pointIdeal (P.map q) (q (u j)) (q (v j))).map
        (algebraMap (doubleCover (P.map q))
          (Localization.Away (ycoord (P.map q))))).IsPrincipal := by
    simpa only [q, J, ← irreducible.maximalIdeal_eq] using closed
  let PK := P.map (algebraMap R K)
  let Pκ := P.map q
  let I := ∏ j, pointIdeal P (u j) (v j)
  let H := ∏ j, X - C (u j)
  have horizontal : H.Monic :=
    monic_prod_of_monic Finset.univ (fun j => X - C (u j))
      (fun j _ => monic_X_sub_C _)
  have pair : I * I.map (starRingEnd (doubleCover P)) =
      Ideal.span {algebraMap R[X] (doubleCover P) H} :=
    point_product_conjugate_pair (IsLocalRing.residue R) P model u v points
  have mapped_points {S : Type*} [CommRing S] (f : R →+* S) :
      I.map (doubleCoverMap f P (P.map f) rfl) =
        ∏ j, pointIdeal (P.map f) (f (u j)) (f (v j)) := by
    change (Ideal.mapHom (doubleCoverMap f P (P.map f) rfl))
      (∏ j, pointIdeal P (u j) (v j)) = _
    rw [map_prod]
    exact Finset.prod_congr rfl (fun j _ =>
      point_ideal_basechange f P (P.map f) rfl (u j) (v j))
  have reduced_factor :
      (∏ j : Fin 5, X - C (roots j)).map (IsLocalRing.residue R) = X ^ 5 - X := by
    rw [← factor]
    exact model
  have distinct := branch_distinct_from_reduction (IsLocalRing.residue R)
    (algebraMap R K) (IsFractionRing.injective R K) roots reduced_factor
  have generic_factor : PK = ∏ j : Fin 5, X - C (algebraMap R K (roots j)) := by
    simp only [PK, factor, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
  have : IsDedekindDomain (doubleCover PK) := by
    have result := branch_dedekind_from_reduction (IsLocalRing.residue R)
      (algebraMap R K) (IsFractionRing.injective R K) roots reduced_factor
    simpa only [← factor] using result
  have : IsDedekindDomain (Localization.Away (ycoord PK)) := ordinate_open_dedekind PK
  have : Module.IsTorsionFree (doubleCover PK) (Localization.Away (ycoord PK)) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (ordinate_open_map_injective PK)
  have : IsDedekindDomain (doubleCover Pκ) := by
    dsimp [Pκ]
    rw [model_closed]
    exact characteristic_five_curve_dedekind κ
  have : IsDedekindDomain (Localization.Away (ycoord Pκ)) := ordinate_open_dedekind Pκ
  have : Module.IsTorsionFree (doubleCover Pκ) (Localization.Away (ycoord Pκ)) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (ordinate_open_map_injective Pκ)
  obtain ⟨two, closed_distinct, closed_factor⟩ := characteristic_five_branch_data κ
  have nonzero : I.map (doubleCoverMap (algebraMap R K) P PK rfl) ≠ ⊥ := by
    rw [mapped_points]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => point_ideal_nonzero PK _ _)
  have result := common_open_torsion_principal_of_closed_principality
    (G := Localization.Away (ycoord PK)) (S := Localization.Away (ycoord Pκ))
    π irreducible P H monic degree horizontal I pair m order_unit odd
    (fun j : Fin 5 => algebraMap R K (roots j)) distinct generic_factor
    nonzero (by rw [mapped_points]; exact power)
    two (fun j : Fin 5 => (j.val : κ)) closed_distinct
    (model_closed.trans closed_factor)
    (by rw [mapped_points]; exact closed')
  simpa only [mapped_points] using result

#print axioms point_product_torsion_kernel

end
end BealCM.FiveFibre.GeometricOdd
