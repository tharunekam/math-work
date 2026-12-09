import FiveNormalRetraction
import FiveGenericOddDedekind
import Mathlib.Algebra.Polynomial.Module.Basic

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower FormalPicard Normalization

/-- Apply a coefficient-linear functional through the standard
polynomial-module equivalence. -/
def polynomialProjection {k K : Type*} [Field k] [Field K] [Algebra k K]
    (functional : K →ₗ[k] k) : K[X] →ₗ[k] k[X] :=
  (PolynomialModule.equivPolynomial (R := k) (S := k)).toLinearMap.comp
    ((PolynomialModule.map k functional).comp
      (PolynomialModule.equivPolynomial (R := k) (S := K)).symm.toLinearMap)

@[simp]
theorem polynomialProjection_monomial {k K : Type*} [Field k] [Field K] [Algebra k K]
    (functional : K →ₗ[k] k) (n : ℕ) (a : K) :
    polynomialProjection functional (monomial n a) = monomial n (functional a) := by
  simp [polynomialProjection]

@[simp]
theorem polynomialProjection_coeff {k K : Type*} [Field k] [Field K] [Algebra k K]
    (functional : K →ₗ[k] k) (P : K[X]) (n : ℕ) :
    (polynomialProjection functional P).coeff n = functional (P.coeff n) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial j a =>
    rw [polynomialProjection_monomial]
    simp only [coeff_monomial]
    split_ifs <;> simp

/-- The coefficient projection commutes with multiplication by every
polynomial defined over the original field. -/
theorem polynomialProjection_mul {k K : Type*} [Field k] [Field K] [Algebra k K]
    (functional : K →ₗ[k] k) (P : k[X]) (Q : K[X]) :
    polynomialProjection functional (P.map (algebraMap k K) * Q) =
      P * polynomialProjection functional Q := by
  ext n
  simp only [polynomialProjection_coeff, coeff_mul, map_sum, coeff_map]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [Algebra.smul_def, smul_eq_mul] using
    functional.map_smul (P.coeff j.1) (Q.coeff j.2)

theorem polynomialProjection_map {k K : Type*} [Field k] [Field K] [Algebra k K]
    (functional : K →ₗ[k] k) (one : functional 1 = 1) (P : k[X]) :
    polynomialProjection functional (P.map (algebraMap k K)) = P := by
  ext n
  rw [polynomialProjection_coeff, coeff_map]
  simpa only [Algebra.smul_def, smul_eq_mul, mul_one, one] using
    functional.map_smul (P.coeff n) (1 : K)

/-- On a hyperelliptic coordinate ring, the coefficient projection is
linear over the entire original coordinate ring. -/
def curveProjection {k K : Type*} [Field k] [Field K] [Algebra k K]
    (P : k[X]) (functional : K →ₗ[k] k) :
    letI : Algebra (doubleCover P) (doubleCover (P.map (algebraMap k K))) :=
      (doubleCoverMap (algebraMap k K) P (P.map (algebraMap k K)) rfl).toAlgebra
    doubleCover (P.map (algebraMap k K)) →ₗ[doubleCover P] doubleCover P := by
  letI : Algebra (doubleCover P) (doubleCover (P.map (algebraMap k K))) :=
    (doubleCoverMap (algebraMap k K) P (P.map (algebraMap k K)) rfl).toAlgebra
  refine {
    toFun := fun z => ⟨polynomialProjection functional z.re, polynomialProjection functional z.im⟩
    map_add' := ?_
    map_smul' := ?_ }
  · intro z w
    apply QuadraticAlgebra.ext <;> simp
  · intro a z
    change
      (⟨polynomialProjection functional
          ((doubleCoverMap (algebraMap k K) P (P.map (algebraMap k K)) rfl a) * z).re,
        polynomialProjection functional
          ((doubleCoverMap (algebraMap k K) P (P.map (algebraMap k K)) rfl a) * z).im⟩ :
          doubleCover P) =
      a * ⟨polynomialProjection functional z.re, polynomialProjection functional z.im⟩
    apply QuadraticAlgebra.ext
    · change
        polynomialProjection functional
          (a.re.map (algebraMap k K) * z.re +
            P.map (algebraMap k K) * a.im.map (algebraMap k K) * z.im) =
        a.re * polynomialProjection functional z.re +
          P * a.im * polynomialProjection functional z.im
      rw [map_add, ← Polynomial.map_mul,
        polynomialProjection_mul, polynomialProjection_mul]
    · change
        polynomialProjection functional
          (a.re.map (algebraMap k K) * z.im +
            a.im.map (algebraMap k K) * z.re +
            0 * a.im.map (algebraMap k K) * z.im) =
        a.re * polynomialProjection functional z.im +
          a.im * polynomialProjection functional z.re +
          0 * a.im * polynomialProjection functional z.im
      simp only [zero_mul, add_zero, map_add, polynomialProjection_mul]

/-- Normality of the actual quadratic coordinate ring descends along
every extension of coefficient fields. -/
theorem curve_normal_descent {k K : Type*} [Field k] [Field K] [Algebra k K]
    (P : k[X]) [IsDomain (doubleCover P)]
    [IsDomain (doubleCover (P.map (algebraMap k K)))]
    [IsIntegrallyClosed (doubleCover (P.map (algebraMap k K)))] :
    IsIntegrallyClosed (doubleCover P) := by
  obtain ⟨functional, one⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero : (1 : K) ≠ 0)
  letI : Algebra (doubleCover P) (doubleCover (P.map (algebraMap k K))) :=
    (doubleCoverMap (algebraMap k K) P (P.map (algebraMap k K)) rfl).toAlgebra
  apply normal_of_linear_retraction (curveProjection P functional)
  apply QuadraticAlgebra.ext
  · change polynomialProjection functional 1 = 1
    simpa using polynomialProjection_map functional one (1 : k[X])
  · change polynomialProjection functional 0 = 0
    exact map_zero _

/-- Five distinct rational branch sections give a Dedekind coordinate
ring over every field of odd characteristic, including the actual finite
residue field of the complete extension. -/
theorem split_odd_dedekind_over_field {k : Type*} [Field k] (two : (2 : k) ≠ 0)
    (E : Fin 5 → k) (injective : Function.Injective E) :
    IsDedekindDomain (doubleCover (∏ j : Fin 5, X - C (E j))) := by
  classical
  let K := AlgebraicClosure k
  let f := algebraMap k K
  let P : k[X] := ∏ j : Fin 5, X - C (E j)
  have degree : P.natDegree = 5 := by
    rw [P, natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)]
    simp
  have factor : P.map f = ∏ j : Fin 5, X - C (f (E j)) := by
    simp [P]
  have distinct : Function.Injective (fun j => f (E j)) := f.injective.comp injective
  have twoK : (2 : K) ≠ 0 := by
    intro zero
    apply two
    exact f.injective (by simpa using zero)
  haveI : IsDomain (doubleCover P) := odd_chart_domain P degree
  haveI : IsDedekindDomain (doubleCover (P.map f)) := by
    rw [factor]
    exact split_odd_dedekind twoK (fun j => f (E j)) distinct
  haveI : IsIntegrallyClosed (doubleCover P) := curve_normal_descent (K := K) P
  haveI : IsNoetherianRing (doubleCover P) := IsNoetherianRing.of_finite k[X] (doubleCover P)
  haveI : Ring.DimensionLEOne (doubleCover P) := Ring.DimensionLEOne.of_isIntegral k[X] (doubleCover P)
  exact { }

#print axioms polynomialProjection_mul
#print axioms curve_normal_descent
#print axioms split_odd_dedekind_over_field
end
end BealCM.FiveFibre.GeometricOdd
