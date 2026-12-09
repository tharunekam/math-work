import FiveUnitDiscriminantNormalization
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Polynomial
open scoped Matrix

namespace BealCM.FiveFibre.ProjectiveCorrespondence
noncomputable section

/-- The discriminant of the actual quadratic power basis is the
usual quadratic coefficient discriminant. -/
theorem quadratic_power_basis_discriminant
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (B : PowerBasis K L) (dimension : B.dim = 2) (b c : K)
    (minimal : minpoly K B.gen = X ^ 2 + C b * X + C c) :
    Algebra.discr K B.basis = b ^ 2 - 4 * c := by
  have : Module.Finite K L := B.finite
  have degree : (minpoly K B.gen).natDegree = 2 :=
    B.natDegree_minpoly.trans dimension
  have next : (minpoly K B.gen).nextCoeff = b := by
    rw [Polynomial.nextCoeff, degree]
    norm_num [minimal]
  have trace_generator : Algebra.trace K L B.gen = -b := by
    rw [B.trace_gen_eq_nextCoeff_minpoly, next]
  have trace_constant (r : K) :
      Algebra.trace K L (algebraMap K L r) = 2 * r := by
    rw [Algebra.trace_algebraMap, B.finrank, dimension, two_nsmul, two_mul]
  have trace_one : Algebra.trace K L 1 = 2 := by
    simpa using trace_constant 1
  have relation :
      B.gen ^ 2 = -(algebraMap K L b * B.gen) - algebraMap K L c := by
    have root := minpoly.aeval K B.gen
    rw [minimal] at root
    simp only [_root_.map_add, _root_.map_mul, _root_.map_pow,
      aeval_X, aeval_C] at root
    linear_combination root
  have trace_square : Algebra.trace K L (B.gen ^ 2) = b ^ 2 - 2 * c := by
    rw [relation, _root_.map_sub, _root_.map_neg, ← Algebra.smul_def,
      LinearMap.map_smul, trace_generator, trace_constant]
    simp only [smul_eq_mul]
    ring
  let e : Fin B.dim ≃ Fin 2 := finCongr dimension
  have first : B.basis (e.symm 0) = 1 := by
    rw [B.basis_eq_pow]
    change B.gen ^ 0 = 1
    exact pow_zero _
  have second : B.basis (e.symm 1) = B.gen := by
    rw [B.basis_eq_pow]
    change B.gen ^ 1 = B.gen
    exact pow_one _
  have reindexed : B.basis ∘ e.symm = ![1, B.gen] := by
    funext i
    fin_cases i
    · exact first
    · exact second
  rw [← Algebra.discr_reindex B.basis e, reindexed,
    Algebra.discr_def, Matrix.det_fin_two]
  change Algebra.trace K L (1 * 1) * Algebra.trace K L (B.gen * B.gen) -
    Algebra.trace K L (1 * B.gen) * Algebra.trace K L (B.gen * 1) =
      b ^ 2 - 4 * c
  simp only [one_mul, mul_one, ← pow_two, trace_one, trace_generator, trace_square]
  ring

/-- Two distinct roots in the residue field force the actual
quadratic discriminant to be a unit in the local base ring. -/
theorem quadratic_discriminant_unit_of_split_fibre
    {R k : Type*} [CommRing R] [Field k]
    (residue : R →+* k) [IsLocalHom residue]
    (b c : R) (a z : k)
    (split : (X ^ 2 + C b * X + C c).map residue =
      (X - C a) * (X - C z)) (distinct : a ≠ z) :
    IsUnit (b ^ 2 - 4 * c) := by
  have expanded : (X - C a) * (X - C z) =
      (X ^ 2 - C (a + z) * X + C (a * z) : k[X]) := by
    simp only [_root_.map_add, _root_.map_mul]
    ring
  have linear : residue b = -(a + z) := by
    have coefficient := congrArg (fun p : k[X] => p.coeff 1) split
    simpa [expanded] using coefficient
  have constant : residue c = a * z := by
    have coefficient := congrArg (fun p : k[X] => p.coeff 0) split
    simpa [expanded] using coefficient
  have reduced : residue (b ^ 2 - 4 * c) = (a - z) ^ 2 := by
    rw [_root_.map_sub, _root_.map_pow, _root_.map_mul,
      _root_.map_ofNat, linear, constant]
    ring
  apply (isUnit_map_iff residue _).mp
  apply isUnit_iff_ne_zero.mpr
  rw [reduced]
  exact pow_ne_zero 2 (sub_ne_zero.mpr distinct)

/-- A split simple quadratic fibre produces two distinct surjective
evaluations of the actual normalization, with the specified generator
values and the original residue map on the base. -/
theorem split_quadratic_normalization_evaluations
    {R K L k : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K] [Field L] [Field k]
    [Algebra R K] [Algebra R L] [Algebra K L]
    [IsScalarTower R K L] [IsFractionRing R K] [Algebra.IsSeparable K L]
    (B : PowerBasis K L) (dimension : B.dim = 2)
    (integral : IsIntegral R B.gen) (b c : R)
    (minimal : minpoly R B.gen = X ^ 2 + C b * X + C c)
    (residue : R →+* k) [IsLocalHom residue]
    (surjective : Function.Surjective residue) (a z : k)
    (split : (X ^ 2 + C b * X + C c).map residue =
      (X - C a) * (X - C z)) (distinct : a ≠ z) :
    ∃ e₀ e₁ : integralClosure R L →+* k,
      Function.Surjective e₀ ∧ Function.Surjective e₁ ∧
      (∀ r, e₀ (algebraMap R (integralClosure R L) r) = residue r) ∧
      (∀ r, e₁ (algebraMap R (integralClosure R L) r) = residue r) ∧
      e₀ (⟨B.gen, integral⟩ : integralClosure R L) = a ∧
      e₁ (⟨B.gen, integral⟩ : integralClosure R L) = z ∧
      RingHom.ker e₀ ≠ RingHom.ker e₁ := by
  obtain ⟨d, value⟩ :=
    quadratic_discriminant_unit_of_split_fibre residue b c a z split distinct
  have minimal_fraction :
      minpoly K B.gen = X ^ 2 + C (algebraMap R K b) * X + C (algebraMap R K c) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' K integral, minimal]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C]
  have discriminant : Algebra.discr K B.basis = algebraMap R K (d : R) := by
    rw [quadratic_power_basis_discriminant B dimension _ _ minimal_fraction, value]
    simp only [_root_.map_sub, _root_.map_pow, _root_.map_mul, _root_.map_ofNat]
  have root_a : (minpoly R B.gen).eval₂ residue a = 0 := by
    rw [← eval_map, minimal, split]
    simp
  have root_z : (minpoly R B.gen).eval₂ residue z = 0 := by
    rw [← eval_map, minimal, split]
    simp
  let e₀ := normalizationFibreEvaluation B integral d discriminant residue a root_a
  let e₁ := normalizationFibreEvaluation B integral d discriminant residue z root_z
  refine ⟨e₀, e₁,
    normalization_fibre_evaluation_surjective B integral d discriminant residue surjective a root_a,
    normalization_fibre_evaluation_surjective B integral d discriminant residue surjective z root_z,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact normalization_fibre_evaluation_algebraMap B integral d discriminant residue a root_a
  · exact normalization_fibre_evaluation_algebraMap B integral d discriminant residue z root_z
  · exact normalization_fibre_evaluation_generator B integral d discriminant residue a root_a
  · exact normalization_fibre_evaluation_generator B integral d discriminant residue z root_z
  · exact normalization_fibre_kernels_ne B integral d discriminant residue surjective
      a z root_a root_z distinct

#print axioms quadratic_power_basis_discriminant
#print axioms quadratic_discriminant_unit_of_split_fibre
#print axioms split_quadratic_normalization_evaluations

end
end BealCM.FiveFibre.ProjectiveCorrespondence
