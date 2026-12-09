import FiveRegisteredFixedInfinity
import FiveFixedInfinityFunctionEquiv
import FiveRegisteredFunctionAction
import FiveMappedOddEquation
import FiveSplitReductionDistinct

open Polynomial

namespace BealCM.FiveFibre.IntegralTower

open GeometricOdd InertiaSupport BealCM.RealCorrespondence
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The registered fixed-infinity model is an actual smooth affine
curve with the original Frey function field. Its exceptional point is
the base-field root, and its closed coordinates retain the local model. -/
theorem registered_fixed_infinity_function_equiv
    (y k : ℤ) (hc : y ^ 4 % 25 = 11 ∨ y ^ 4 % 25 = 21)
    {E : Type*} [Field E] [CharZero E] [IsAlgClosed E]
    (f : BinaryRing (-12 * (y : ℤ_[5])) →+* E) (injective : Function.Injective f) :
    let a := -12 * (y : ℤ_[5])
    let R := BinaryRing a
    let lambda := zetaB a - 1
    let beta := betaB a
    let P := sextic (k : E) (-12 * (y : E))
    letI : IsDomain (doubleCover P) := registered_original_curve_domain y k hc f injective
    let F := FractionRing (doubleCover P)
    let g := algebraMap (doubleCover P) F
    let c := curveConstants (F := F) P
    let h := c.comp f
    ∃ (s : ℤ_[5]) (r dr : Fin 5 → R) (bi : R) (A : Rˣ) (units : Fin 5 → Rˣ),
      beta * bi = 1 ∧
      (∀ j, (5 : R) ∣ r j - beta * zetaB a ^ j.val) ∧
      (A : R) = (r 0 - constant a s) * bi ∧
      (∀ j, (units j : R) = (A : R) + lambda * (dr j * bi)) ∧
      residue a (A : R) = 1 ∧ residue a (fixedInfinityScale units : R) = 1 ∧
      (fixedInfinityBranch A (fun j => dr j * bi) units).map (residue a) = X ^ 5 - X ∧
      let Q := (fixedInfinityBranch A (fun j => dr j * bi) units).map f
      ∃ dedekind : IsDedekindDomain (doubleCover Q),
        letI := dedekind
        Q.natDegree = 5 ∧
        (∀ u v : E, v ^ 2 = Q.eval u → Q.derivative.eval u ≠ 0 ∨ 2 * v ≠ 0) ∧
        let t := (g (xcoord P) - h (r 0)) / (h lambda * h beta)
        let v := g (ycoord P) / (h (eta a) ^ 5 * h beta ^ 3)
        let den := h (A : R) + h lambda * t
        let scale := h (fixedInfinityScale units : R)
        ∃ e : FractionRing (doubleCover Q) ≃+* F,
          (∀ z : E, e (algebraMap (doubleCover Q) (FractionRing (doubleCover Q))
            (scalar Q z)) = c z) ∧
          e (algebraMap (doubleCover Q) (FractionRing (doubleCover Q)) (xcoord Q)) =
            scale * h (A : R) * t / den ∧
          e (algebraMap (doubleCover Q) (FractionRing (doubleCover Q)) (ycoord Q)) =
            scale ^ 2 * h (A : R) ^ 5 * v / den ^ 3 := by
  let a := -12 * (y : ℤ_[5])
  let R := BinaryRing a
  have : IsDomain R := registered_integral_domain y hc
  let lambda := zetaB a - 1
  let beta := betaB a
  let P := sextic (k : E) (-12 * (y : E))
  have : IsDomain (doubleCover P) := registered_original_curve_domain y k hc f injective
  let F := FractionRing (doubleCover P)
  let g := algebraMap (doubleCover P) F
  let c := curveConstants (F := F) P
  let : Algebra E F := c.toAlgebra
  let h := c.comp f
  let U := g (xcoord P)
  let W := g (ycoord P)
  obtain ⟨s, r, dr, bi, A, units, inverse, factor, near, differences,
      valueA, values, redA, _, redScale, closed⟩ :=
    registered_fixed_infinity_parameters y k hc
  let Q := (fixedInfinityBranch A (fun j => dr j * bi) units).map f
  have degree : Q.natDegree = 5 :=
    ((fixed_infinity_monic A (fun j => dr j * bi) units).natDegree_map f).trans
      (fixed_infinity_degree A (fun j => dr j * bi) units)
  have smooth : ∀ u v : E, v ^ 2 = Q.eval u →
      Q.derivative.eval u ≠ 0 ∨ 2 * v ≠ 0 :=
    split_quintic_smooth_after_reduction (residue a) f injective
      (fixedInfinityRoots A (fun j => dr j * bi) units) closed (by norm_num)
  have dedekind : IsDedekindDomain (doubleCover Q) := smooth_odd_dedekind Q degree smooth
  have : IsDedekindDomain (doubleCover Q) := dedekind
  have lambda_nonzero : f lambda ≠ 0 := by
    intro zero
    exact sub_ne_zero.mpr (registered_zeta_ne_one y hc)
      (injective (by simpa only [map_zero] using zero))
  have inverseF : f beta * f bi = 1 := by rw [← map_mul, inverse, map_one]
  have beta_nonzero : f beta ≠ 0 := by
    intro zero
    rw [zero, zero_mul] at inverseF
    exact zero_ne_one inverseF
  have eta_nonzero : f (eta a) ≠ 0 := by
    intro zero
    apply lambda_nonzero
    rw [← eta_square a, map_pow, zero, zero_pow (by decide)]
  have A_nonzero : f (A : R) ≠ 0 := (A.isUnit.map f).ne_zero
  have scale_nonzero : f (fixedInfinityScale units : R) ≠ 0 :=
    ((fixedInfinityScale units).isUnit.map f).ne_zero
  have coefficientA : f (A : R) = (f (r 0) - f (constant a s)) / f beta := by
    rw [valueA, map_mul, map_sub]
    apply (eq_div_iff beta_nonzero).mpr
    calc
      (f (r 0) - f (constant a s)) * f bi * f beta =
          (f (r 0) - f (constant a s)) * (f beta * f bi) := by ring
      _ = _ := by rw [inverseF, mul_one]
  have lambdaH : h lambda ≠ 0 := by
    simpa only [map_zero] using c.injective.ne lambda_nonzero
  have betaH : h beta ≠ 0 := by
    simpa only [map_zero] using c.injective.ne beta_nonzero
  have etaH : h (eta a) ≠ 0 := by
    simpa only [map_zero] using c.injective.ne eta_nonzero
  have coefficientH : h (A : R) =
      (h (r 0) - h (constant a s)) / h beta := by
    simpa only [map_div₀, map_sub] using congrArg c coefficientA
  obtain ⟨original, _, U_nonscalar⟩ := fraction_curve_coordinates (F := F) P
  have integer_coefficients (n : ℤ) : h (constant a (n : ℤ_[5])) = (n : F) := by
    change h (constantHom a (n : ℤ_[5])) = _
    simp
  have parameter : h (constant a a) = -12 * (y : F) := by
    change h (constantHom a (-12 * (y : ℤ_[5]))) = _
    simp
  have original_equation : W ^ 2 =
      (sextic (h (constant a (k : ℤ_[5]))) (h (constant a a))).eval U := by
    simpa [P, map_sextic, integer_coefficients, parameter] using original
  let t := (U - h (r 0)) / (h lambda * h beta)
  let v := W / (h (eta a) ^ 5 * h beta ^ 3)
  let den := h (A : R) + h lambda * t
  have affine : v ^ 2 =
      (affineBranch (h (A : R)) (h lambda) (fun j => h (dr j * bi))).eval t := by
    simpa only [map_mul, map_pow] using
      mapped_normalized_equation h (constant a (k : ℤ_[5])) (constant a a)
        (r 0) (constant a s) lambda beta bi (eta a) r dr A inverse
        (eta_square a) lambdaH differences factor valueA U W original_equation
  have denominator : den ≠ 0 := by
    have equation := (fixed_infinity_original_coordinates U W (h (r 0))
      (h (constant a s)) (h lambda) (h beta) (h (eta a)) (h (A : R))
      (h (fixedInfinityScale units : R)) betaH lambdaH etaH coefficientH
      (U_nonscalar (f (constant a s)))).1
    change h (A : R) + h lambda * t ≠ 0
    rw [equation]
    exact div_ne_zero (U_nonscalar (f (constant a s))) betaH
  have equation := mapped_fixed_infinity_equation h lambda A
    (fun j => dr j * bi) units values t v denominator affine
  obtain ⟨e, constants, abscissa, ordinate⟩ :=
    fixed_infinity_curve_function_equiv P Q (f (r 0)) (f (constant a s))
      (f lambda) (f beta) (f (eta a)) (f (A : R))
      (f (fixedInfinityScale units : R)) lambda_nonzero beta_nonzero eta_nonzero
      A_nonzero scale_nonzero coefficientA
      (by
        rw [Polynomial.aeval_def, ← Polynomial.eval_map]
        simpa only [Q, Polynomial.map_map] using equation)
  exact ⟨s, r, dr, bi, A, units, inverse, near, valueA, values, redA, redScale,
    closed, dedekind, degree, smooth, e, constants, abscissa, ordinate⟩

#print axioms registered_fixed_infinity_function_equiv

end
end BealCM.FiveFibre.IntegralTower
