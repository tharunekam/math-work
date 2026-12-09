import FivePointedFunctionEquiv
import FiveRegisteredReciprocalFunctions
import FiveSplitReductionDistinct

open Polynomial
namespace BealCM.FiveFibre.IntegralTower
open GeometricOdd InertiaSupport BealCM.RealCorrespondence
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The registered reciprocal model has its actual smooth Dedekind
coordinate ring and an actual coefficient-preserving isomorphism to
the original Frey function field. -/
theorem registered_odd_function_equiv
    (y k : ℤ) (hc : y ^ 4 % 25 = 11 ∨ y ^ 4 % 25 = 21)
    (i : ℤ_[5]) (hi : i ^ 2 = -1)
    {E : Type*} [Field E] [CharZero E] [IsAlgClosed E]
    (f : BinaryRing (-12 * (y : ℤ_[5])) →+* E) (injective : Function.Injective f) :
    let a := -12 * (y : ℤ_[5])
    let R := BinaryRing a
    let lambda := zetaB a - 1
    let b := betaB a
    let P := sextic (k : E) (-12 * (y : E))
    letI : IsDomain (doubleCover P) := registered_original_curve_domain y k hc f injective
    let F := FractionRing (doubleCover P)
    let g := algebraMap (doubleCover P) F
    let c := curveConstants (F := F) P
    let h := c.comp f
    ∃ (r₀ : R) (A : Rˣ) (V : Fin 4 → Rˣ),
      let Q := (oddBranch lambda A V).map f
      ∃ dedekind : IsDedekindDomain (doubleCover Q),
        letI := dedekind
        Q.natDegree = 5 ∧
        (5 : R) ∣ r₀ - b ∧
        (oddBranch lambda A V).map (residue a) = X ^ 5 - X ∧
        (∀ u v : E, v ^ 2 = Q.eval u → Q.derivative.eval u ≠ 0 ∨ 2 * v ≠ 0) ∧
        let x := (g (xcoord P) - h r₀) / h (lambda * b)
        let v := g (ycoord P) / h (eta a ^ 5 * b ^ 3)
        let l := h (oddScale A V : R)
        ∃ e : FractionRing (doubleCover Q) ≃+* F,
          (∀ t : E, e (algebraMap (doubleCover Q) (FractionRing (doubleCover Q))
            (scalar Q t)) = c t) ∧
          e (algebraMap (doubleCover Q) (FractionRing (doubleCover Q)) (xcoord Q)) = l / x ∧
          e (algebraMap (doubleCover Q) (FractionRing (doubleCover Q)) (ycoord Q)) =
            l ^ 2 * v / x ^ 3 := by
  let a := -12 * (y : ℤ_[5])
  let R := BinaryRing a
  have : IsDomain R := registered_integral_domain y hc
  let lambda := zetaB a - 1
  let b := betaB a
  let P := sextic (k : E) (-12 * (y : E))
  have : IsDomain (doubleCover P) := registered_original_curve_domain y k hc f injective
  let F := FractionRing (doubleCover P)
  let g := algebraMap (doubleCover P) F
  let c := curveConstants (F := F) P
  let : Algebra E F := c.toAlgebra
  let h := c.comp f
  obtain ⟨s, r, D, bi, A, V, inverse, near, _, _, _, _, _, _, closed, _, _, _,
      equation, _, _, _, transcendental⟩ :=
    registered_reciprocal_model_with_near y k hc i hi f injective
  let Q := (oddBranch lambda A V).map f
  have degree : Q.natDegree = 5 :=
    ((oddBranch_monic lambda A V).natDegree_map f).trans (oddBranch_degree lambda A V)
  have smooth : ∀ u v : E, v ^ 2 = Q.eval u →
      Q.derivative.eval u ≠ 0 ∨ 2 * v ≠ 0 :=
    split_quintic_smooth_after_reduction (residue a) f injective
      (oddRoots lambda A V) closed (by norm_num)
  have dedekind : IsDedekindDomain (doubleCover Q) := smooth_odd_dedekind Q degree smooth
  have : IsDedekindDomain (doubleCover Q) := dedekind
  have lambda_nonzero : f lambda ≠ 0 := by
    intro zero
    exact sub_ne_zero.mpr (registered_zeta_ne_one y hc)
      (injective (by simpa only [map_zero] using zero))
  have beta_nonzero : f b ≠ 0 := by
    have unit : f b * f bi = 1 := by rw [← map_mul, inverse, map_one]
    intro zero
    rw [zero, zero_mul] at unit
    exact zero_ne_one unit
  have eta_nonzero : f (eta a) ≠ 0 := by
    intro zero
    apply lambda_nonzero
    rw [← eta_square a, map_pow, zero, zero_pow (by decide)]
  have scaleX : f (lambda * b) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero lambda_nonzero beta_nonzero
  have scaleY : f (eta a ^ 5 * b ^ 3) ≠ 0 := by
    rw [map_mul, map_pow, map_pow]
    exact mul_ne_zero (pow_ne_zero 5 eta_nonzero) (pow_ne_zero 3 beta_nonzero)
  have scaleL : f (oddScale A V : R) ≠ 0 :=
    ((oddScale A V).isUnit.map f).ne_zero
  obtain ⟨e, constants, abscissa, ordinate⟩ :=
    pointed_reciprocal_curve_equiv P Q (f (r 0)) (f (lambda * b))
      (f (eta a ^ 5 * b ^ 3)) (f (oddScale A V : R)) scaleX scaleY scaleL
      (by
        rw [Polynomial.aeval_def, ← Polynomial.eval_map]
        simpa only [Q, Polynomial.map_map] using equation)
      transcendental
  exact ⟨r 0, A, V, dedekind, degree, by simpa using near 0,
    closed, smooth, e, constants, abscissa, ordinate⟩

#print axioms registered_odd_function_equiv

end
end BealCM.FiveFibre.IntegralTower
