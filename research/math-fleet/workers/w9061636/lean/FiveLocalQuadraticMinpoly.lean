import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Polynomial

namespace BealCM.FiveFibre.ProjectiveCorrespondence
noncomputable section

/-- The local quadratic coefficient presentation is monic of degree two. -/
theorem monic_quadratic_coefficients
    {R : Type*} [CommRing R] [Nontrivial R] (b c : R) :
    (X ^ 2 + C b * X + C c : R[X]).Monic ∧
      (X ^ 2 + C b * X + C c : R[X]).natDegree = 2 := by
  let g : R[X] := X ^ 2 + C b * X + C c
  have coefficient : g.coeff 2 = 1 := by
    simp only [g, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have degree : g.natDegree = 2 := natDegree_eq_of_le_of_coeff_ne_zero
    (by dsimp [g]; compute_degree!)
    (by rw [coefficient]; exact one_ne_zero)
  refine ⟨?_, degree⟩
  change g.leadingCoeff = 1
  rw [leadingCoeff, degree, coefficient]

/-- A unit leading coefficient in the local source order makes the
actual root of the generic irreducible polynomial integral. Its local
minimal polynomial is the monic quadratic obtained by normalization. -/
theorem adjoin_root_local_quadratic_minpoly
    {R F : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field F] [Algebra R F] [IsFractionRing R F]
    (q : F[X]) [Fact (Irreducible q)] (leading : Rˣ) (b c : R)
    (presentation : q =
      C (algebraMap R F (leading : R)) *
        (X ^ 2 + C b * X + C c).map (algebraMap R F)) :
    IsIntegral R (AdjoinRoot.root q) ∧
      minpoly R (AdjoinRoot.root q) = X ^ 2 + C b * X + C c ∧
      (AdjoinRoot.powerBasis (Fact.out : Irreducible q).ne_zero).dim = 2 := by
  let L := AdjoinRoot q
  let g : R[X] := X ^ 2 + C b * X + C c
  obtain ⟨monic, degree⟩ := monic_quadratic_coefficients b c
  have nonzero : q ≠ 0 := (Fact.out : Irreducible q).ne_zero
  have leading_nonzero : algebraMap R F (leading : R) ≠ 0 :=
    (leading.isUnit.map (algebraMap R F)).ne_zero
  have mapped_monic : (g.map (algebraMap R F)).Monic := monic.map _
  have field_root : aeval (AdjoinRoot.root q) (g.map (algebraMap R F)) = 0 := by
    have root : aeval (AdjoinRoot.root q) q = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    rw [presentation, _root_.map_mul, aeval_C] at root
    have scalar_nonzero : algebraMap F L (algebraMap R F (leading : R)) ≠ 0 := by
      simpa only [_root_.map_zero] using (algebraMap F L).injective.ne leading_nonzero
    exact (mul_eq_zero.mp root).resolve_left scalar_nonzero
  have root : aeval (AdjoinRoot.root q) g = 0 := by
    have coefficients : (algebraMap F L).comp (algebraMap R F) = algebraMap R L := by
      apply RingHom.ext
      intro a
      exact (IsScalarTower.algebraMap_apply R F L a).symm
    exact (Polynomial.aeval_eq_aeval_map coefficients g (AdjoinRoot.root q)).trans field_root
  have integral : IsIntegral R (AdjoinRoot.root q) := ⟨g, monic, root⟩
  have leading_value : q.leadingCoeff = algebraMap R F (leading : R) := by
    rw [presentation, leadingCoeff_mul, leadingCoeff_C, mapped_monic.leadingCoeff, mul_one]
  have field_minimal : minpoly F (AdjoinRoot.root q) = g.map (algebraMap R F) := by
    rw [AdjoinRoot.minpoly_root nonzero, leading_value, presentation]
    calc
      C (algebraMap R F (leading : R)) * g.map (algebraMap R F) *
          C ((algebraMap R F (leading : R))⁻¹) =
          (C (algebraMap R F (leading : R)) *
            C ((algebraMap R F (leading : R))⁻¹)) * g.map (algebraMap R F) := by ring
      _ = g.map (algebraMap R F) := by
        rw [← _root_.map_mul, mul_inv_cancel₀ leading_nonzero,
          _root_.map_one, one_mul]
  have minimal : minpoly R (AdjoinRoot.root q) = g := by
    apply Polynomial.map_injective (algebraMap R F) (IsFractionRing.injective R F)
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' F integral, field_minimal]
  refine ⟨integral, minimal, ?_⟩
  change q.natDegree = 2
  rw [presentation, natDegree_C_mul_of_isUnit
    (leading.isUnit.map (algebraMap R F)), monic.natDegree_map (algebraMap R F), degree]

#print axioms monic_quadratic_coefficients
#print axioms adjoin_root_local_quadratic_minpoly

end
end BealCM.FiveFibre.ProjectiveCorrespondence
