import FiveFiniteResidueSupport
import FiveIntegralPointIdeals

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower InertiaSupport

/-- Finitely many geometric points and any prescribed finite
coefficient support lie in one actual finite intermediate field. -/
theorem finite_generic_point_coordinates {K Ω ι : Type*}
    [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Fintype ι]
    (P : K[X]) (u v : ι → Ω)
    (points : ∀ j, (v j) ^ 2 = (P.map (algebraMap K Ω)).eval (u j))
    (extra : Finset Ω) :
    ∃ F : IntermediateField K Ω, FiniteDimensional K F ∧
      ∃ u' v' : ι → F,
        (∀ j, (u' j : Ω) = u j) ∧ (∀ j, (v' j : Ω) = v j) ∧
        (∀ j, (v' j) ^ 2 = (P.map (algebraMap K F)).eval (u' j)) ∧
        ∀ coefficient ∈ extra, coefficient ∈ Set.range F.val.toRingHom := by
  classical
  let coefficients := (extra ∪ Finset.univ.image u) ∪ Finset.univ.image v
  let F := IntermediateField.adjoin K (coefficients : Set Ω)
  have finite : FiniteDimensional K F := finite_coefficient_field coefficients
  have abscissa_mem (j : ι) : u j ∈ coefficients :=
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
  have ordinate_mem (j : ι) : v j ∈ coefficients :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  let u' : ι → F := fun j =>
    ⟨u j, IntermediateField.subset_adjoin K (coefficients : Set Ω) (abscissa_mem j)⟩
  let v' : ι → F := fun j =>
    ⟨v j, IntermediateField.subset_adjoin K (coefficients : Set Ω) (ordinate_mem j)⟩
  have polynomial :
      (P.map (algebraMap K F)).map F.val.toRingHom = P.map (algebraMap K Ω) := by
    rw [Polynomial.map_map]
    congr 1
    apply RingHom.ext
    intro r
    exact F.val.commutes r
  refine ⟨F, finite, u', v', (fun _ => rfl), (fun _ => rfl), ?_, ?_⟩
  · intro j
    apply F.val.injective
    rw [map_pow]
    change (v j) ^ 2 = F.val ((P.map (algebraMap K F)).eval (u' j))
    rw [← eval₂_at_apply, ← eval_map, polynomial]
    exact points j
  · intro coefficient member
    have belongs : coefficient ∈ coefficients :=
      Finset.mem_union_left _ (Finset.mem_union_left _ member)
    exact ⟨⟨coefficient,
      IntermediateField.subset_adjoin K (coefficients : Set Ω) belongs⟩, rfl⟩

#print axioms finite_generic_point_coordinates

end
end BealCM.FiveFibre.GeometricOdd
