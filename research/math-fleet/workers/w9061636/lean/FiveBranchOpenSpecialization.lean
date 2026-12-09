import FivePointPrincipalReduction
import Mathlib.RingTheory.Ideal.Maps

open Polynomial
open scoped BigOperators

namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower

/-- A branch point disappears on the actual ordinate-open curve. -/
theorem branch_point_ordinate_open {k S : Type*} [CommRing k] [CommRing S]
    (P : k[X]) (g : doubleCover P →+* S)
    (ordinate_unit : IsUnit (g (ycoord P))) (u : k) :
    (pointIdeal P u 0).map g = ⊤ := by
  have ordinate_member : ycoord P ∈ pointIdeal P u 0 := by
    apply Submodule.mem_sup_left
    rw [map_zero, sub_zero]
    exact Ideal.subset_span rfl
  obtain ⟨unit, unit_value⟩ := ordinate_unit
  apply (Ideal.eq_top_iff_one _).mpr
  have product_member := ((pointIdeal P u 0).map g).mul_mem_left
    (↑unit⁻¹ : S) (Ideal.mem_map_of_mem g ordinate_member)
  simpa only [← unit_value, Units.inv_mul] using product_member

/-- An actual principal relation between a branch-reducing section and
integral replacement sections makes the replacement product principal
on the closed ordinate-open curve. -/
theorem horizontal_branch_relation_open {R K S ι : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing S] [Fintype ι]
    [CharP (IsLocalRing.ResidueField R) 5]
    (P : R[X]) (monic : P.Monic) (degree : P.natDegree = 5)
    (model : P.map (IsLocalRing.residue R) = X ^ 5 - X)
    (u₀ v₀ : R) (point₀ : v₀ ^ 2 = P.eval u₀)
    (ordinate₀ : IsLocalRing.residue R v₀ = 0)
    (u v : ι → R) (points : ∀ j, (v j) ^ 2 = P.eval (u j))
    (principal :
      (pointIdeal (P.map (algebraMap R K))
        (algebraMap R K u₀) (algebraMap R K v₀) *
        (∏ j, pointIdeal (P.map (algebraMap R K))
          (algebraMap R K (u j)) (algebraMap R K (v j)))).IsPrincipal)
    (g : doubleCover (P.map (IsLocalRing.residue R)) →+* S)
    (ordinate_unit : IsUnit (g (ycoord (P.map (IsLocalRing.residue R))))) :
    ((∏ j, pointIdeal (P.map (IsLocalRing.residue R))
      (IsLocalRing.residue R (u j)) (IsLocalRing.residue R (v j))).map g).IsPrincipal := by
  classical
  let U : Option ι → R := fun j => j.elim u₀ u
  let V : Option ι → R := fun j => j.elim v₀ v
  have combined_points (j : Option ι) : (V j) ^ 2 = P.eval (U j) := by
    cases j with
    | none => exact point₀
    | some j => exact points j
  have generic :
      (∏ j : Option ι, pointIdeal (P.map (algebraMap R K))
        (algebraMap R K (U j)) (algebraMap R K (V j))).IsPrincipal := by
    simpa only [Fintype.prod_option, U, V, Option.elim_none,
      Option.elim_some] using principal
  have reduced := horizontal_point_power_reduction P monic degree model U V
    combined_points 1 (by simpa only [pow_one] using generic)
  let q := IsLocalRing.residue R
  let Pc := P.map q
  let branch := pointIdeal Pc (q u₀) (q v₀)
  let replacements := ∏ j, pointIdeal Pc (q (u j)) (q (v j))
  have closed_principal : (branch * replacements).IsPrincipal := by
    simpa only [pow_one, Fintype.prod_option, U, V, Option.elim_none,
      Option.elim_some] using reduced
  letI : (branch * replacements).IsPrincipal := closed_principal
  have mapped : ((branch * replacements).map g).IsPrincipal := inferInstance
  have branch_top : branch.map g = ⊤ := by
    change (pointIdeal Pc (q u₀) (q v₀)).map g = ⊤
    rw [ordinate₀]
    exact branch_point_ordinate_open Pc g ordinate_unit (q u₀)
  simpa only [Ideal.map_mul, branch_top, top_mul] using mapped

/-- A finite family of actual branch-moving principal relations yields
one principal replacement divisor on every closed ordinate-open target. -/
theorem branch_family_replacement_open {R K S ι κ : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing S] [Fintype ι] [Fintype κ]
    [CharP (IsLocalRing.ResidueField R) 5]
    (P : R[X]) (monic : P.Monic) (degree : P.natDegree = 5)
    (model : P.map (IsLocalRing.residue R) = X ^ 5 - X)
    (u₀ v₀ : ι → R) (points₀ : ∀ j, (v₀ j) ^ 2 = P.eval (u₀ j))
    (ordinates₀ : ∀ j, IsLocalRing.residue R (v₀ j) = 0)
    (u v : ι → κ → R) (points : ∀ j l, (v j l) ^ 2 = P.eval (u j l))
    (principal : ∀ j,
      (pointIdeal (P.map (algebraMap R K))
        (algebraMap R K (u₀ j)) (algebraMap R K (v₀ j)) *
        (∏ l, pointIdeal (P.map (algebraMap R K))
          (algebraMap R K (u j l)) (algebraMap R K (v j l)))).IsPrincipal)
    (g : doubleCover (P.map (IsLocalRing.residue R)) →+* S)
    (ordinate_unit : IsUnit (g (ycoord (P.map (IsLocalRing.residue R))))) :
    ((∏ j, ∏ l, pointIdeal (P.map (IsLocalRing.residue R))
      (IsLocalRing.residue R (u j l)) (IsLocalRing.residue R (v j l))).map g).IsPrincipal := by
  classical
  have one (j : ι) := horizontal_branch_relation_open P monic degree model
    (u₀ j) (v₀ j) (points₀ j) (ordinates₀ j) (u j) (v j) (points j)
    (principal j) g ordinate_unit
  choose a generators using one
  refine ⟨∏ j, a j, ?_⟩
  change (Ideal.mapHom g) (∏ j, ∏ l,
    pointIdeal (P.map (IsLocalRing.residue R))
      (IsLocalRing.residue R (u j l)) (IsLocalRing.residue R (v j l))) = _
  rw [map_prod]
  simp_rw [generators]
  rw [Ideal.prod_span_singleton]

#print axioms branch_point_ordinate_open
#print axioms horizontal_branch_relation_open
#print axioms branch_family_replacement_open

end
end BealCM.FiveFibre.GeometricOdd
