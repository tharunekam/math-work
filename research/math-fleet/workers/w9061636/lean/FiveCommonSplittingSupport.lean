import FiveFiniteBranchFamily
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open Normalization

/-- The splitting fields of finitely many monic polynomials embed into
the splitting field of their product. Their actual integral closures
map compatibly into its one complete coefficient order. -/
theorem common_finite_splitting_support {ι : Type*} [Fintype ι]
    (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (Q : ι → R[X]) (monic : ∀ j, (Q j).Monic) :
    let L := ((∏ j, Q j).map (algebraMap R K)).SplittingField
    letI : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
    let C := integralClosure R L
    ∃ dvr : IsDiscreteValuationRing C, letI := dvr
      IsFractionRing C L ∧ IsAdicComplete (IsLocalRing.maximalIdeal C) C ∧
      Module.Finite R C ∧
      ∀ j,
        let Lj := ((Q j).map (algebraMap R K)).SplittingField
        letI : Algebra R Lj := ((algebraMap K Lj).comp (algebraMap R K)).toAlgebra
        let Cj := integralClosure R Lj
        ∃ (embedding : Lj →ₐ[K] L) (inclusion : Cj →ₐ[R] C),
          Function.Injective inclusion ∧
          ∀ z : Cj, algebraMap C L (inclusion z) = embedding (algebraMap Cj Lj z) := by
  classical
  let L := ((∏ j, Q j).map (algebraMap R K)).SplittingField
  let : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq' rfl
  let C := integralClosure R L
  obtain ⟨dvr, fraction, complete, finite, _split⟩ :=
    finite_complete_polynomial_family R K Q monic
  have : IsDiscreteValuationRing C := dvr
  refine ⟨dvr, fraction, complete, finite, ?_⟩
  intro j
  let Lj := ((Q j).map (algebraMap R K)).SplittingField
  let : Algebra R Lj := ((algebraMap K Lj).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K Lj := IsScalarTower.of_algebraMap_eq' rfl
  let Cj := integralClosure R Lj
  have split_product :
      (∏ j, ((Q j).map (algebraMap R K)).map (algebraMap K L)).Splits := by
    simpa only [Polynomial.map_prod] using
      SplittingField.splits ((∏ j, Q j).map (algebraMap R K))
  have split : (((Q j).map (algebraMap R K)).map (algebraMap K L)).Splits :=
    (splits_prod_iff (fun j _ =>
      (((monic j).map (algebraMap R K)).map (algebraMap K L)).ne_zero)).mp
        split_product j (Finset.mem_univ j)
  let embedding : Lj →ₐ[K] L := SplittingField.lift ((Q j).map (algebraMap R K)) split
  let : Algebra Cj L :=
    (embedding.toRingHom.comp (algebraMap Cj Lj)).toAlgebra
  have : IsScalarTower R Cj L := IsScalarTower.of_algebraMap_eq (fun r => by
    change algebraMap R L r =
      embedding (algebraMap Cj Lj (algebraMap R Cj r))
    rw [← IsScalarTower.algebraMap_apply R Cj Lj]
    change algebraMap K L (algebraMap R K r) =
      embedding (algebraMap K Lj (algebraMap R K r))
    exact (embedding.commutes _).symm)
  let inclusion : Cj →ₐ[R] C := IsIntegralClosure.lift R C L
  have in_field (z : Cj) : algebraMap C L (inclusion z) = embedding (algebraMap Cj Lj z) :=
    IsIntegralClosure.algebraMap_lift R C L z
  have injective : Function.Injective inclusion := by
    intro z w equal
    apply Subtype.val_injective
    apply embedding.injective
    rw [← in_field z, ← in_field w, equal]
  exact ⟨embedding, inclusion, injective, in_field⟩

#print axioms common_finite_splitting_support

end
end BealCM.FiveFibre.GeometricOdd
