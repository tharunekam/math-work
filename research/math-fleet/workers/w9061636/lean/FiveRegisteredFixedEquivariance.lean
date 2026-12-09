import FiveFreyFixedInfinityAction
import FiveRegisteredFixedFunctionEquiv
import FiveRegisteredCorrespondenceIrreducible

open Polynomial

namespace BealCM.FiveFibre.IntegralTower

open GeometricOdd InertiaSupport BealCM.RealCorrespondence
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The registered coefficient order supplies an actual smooth odd
model with closed equation X^5-X and a genuine Frey class endomorphism
commuting with every base-fixing coefficient automorphism that fixes
the chosen real square root. All curve actions are constructed. -/
theorem registered_fixed_frey_equivariance
    (y k : ℤ) (hc : y ^ 4 % 25 = 11 ∨ y ^ 4 % 25 = 21)
    (parameter_nonzero : k ≠ 0)
    {E : Type*} [Field E] [CharZero E] [IsAlgClosed E]
    (f : BinaryRing (-12 * (y : ℤ_[5])) →+* E)
    (injective : Function.Injective f)
    (rootFive : E) (square_root : rootFive ^ 2 = 5) :
    let a := -12 * (y : ℤ_[5])
    let R := BinaryRing a
    let P := sextic (k : E) (-12 * (y : E))
    letI : IsDomain (doubleCover P) := registered_original_curve_domain y k hc f injective
    let F := FractionRing (doubleCover P)
    let g := algebraMap (doubleCover P) F
    ∃ Q0 : R[X],
      Q0.Monic ∧ Q0.natDegree = 5 ∧ Q0.map (residue a) = X ^ 5 - X ∧
      let Q := Q0.map f
      ∃ dedekind : IsDedekindDomain (doubleCover Q),
        letI := dedekind
        ∃ (degree : Q.natDegree = 5)
          (smooth : ∀ u v : E, v ^ 2 = Q.eval u →
            Q.derivative.eval u ≠ 0 ∨ 2 * v ≠ 0)
          (e : FractionRing (doubleCover Q) ≃+* F)
          (constants : ∀ z : E,
            e (algebraMap (doubleCover Q) (FractionRing (doubleCover Q)) (scalar Q z)) =
              g (scalar P z)),
          ∀ rho : E ≃+* E,
            (∀ t : ℤ_[5], rho (f (constant a t)) = f (constant a t)) →
            rho rootFive = rootFive →
            ∃ alpha : doubleCover Q ≃+* doubleCover Q,
              (∀ z : E, alpha (scalar Q z) = scalar Q (rho z)) ∧
              (∀ z : doubleCover Q,
                coefficientFunctionFieldAction P (registeredCoefficientSymmetry y k rho)
                    (e (algebraMap (doubleCover Q) (FractionRing (doubleCover Q)) z)) =
                  e (algebraMap (doubleCover Q) (FractionRing (doubleCover Q)) (alpha z))) ∧
              ∀ D : ClassGroup (doubleCover Q),
                freyClassCorrespondence P Q degree smooth (5 * (k : E)) (y : E)
                    rootFive (registered_frey_polynomial (k : E) (y : E))
                    square_root
                    (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr parameter_nonzero))
                    e constants (classEquiv alpha D) =
                  classEquiv alpha
                    (freyClassCorrespondence P Q degree smooth (5 * (k : E)) (y : E)
                      rootFive (registered_frey_polynomial (k : E) (y : E))
                      square_root
                      (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr parameter_nonzero))
                      e constants D) := by
  let a := -12 * (y : ℤ_[5])
  let R := BinaryRing a
  let lambda := zetaB a - 1
  let beta := betaB a
  let P := sextic (k : E) (-12 * (y : E))
  have : IsDomain (doubleCover P) := registered_original_curve_domain y k hc f injective
  let F := FractionRing (doubleCover P)
  let g := algebraMap (doubleCover P) F
  let c := curveConstants (F := F) P
  let h := c.comp f
  let U := g (xcoord P)
  let V := g (ycoord P)
  obtain ⟨s, roots, dr, bi, A, units, inverse, _, valueA, _, _, _, closed,
      dedekind, degree, smooth, e, constants, abscissa, ordinate⟩ :=
    registered_fixed_infinity_function_equiv y k hc f injective
  let Q0 := fixedInfinityBranch A (fun j => dr j * bi) units
  let Q := Q0.map f
  have : IsDedekindDomain (doubleCover Q) := dedekind
  have nonzeroLambda : f lambda ≠ 0 := by
    intro zero
    exact sub_ne_zero.mpr (registered_zeta_ne_one y hc)
      (injective (by simpa only [map_zero] using zero))
  have inverseF : f beta * f bi = 1 := by rw [← map_mul, inverse, map_one]
  have nonzeroBeta : f beta ≠ 0 := by
    intro zero
    rw [zero, zero_mul] at inverseF
    exact zero_ne_one inverseF
  have nonzeroEta : f (eta a) ≠ 0 := by
    intro zero
    apply nonzeroLambda
    rw [← eta_square a, map_pow, zero, zero_pow (by decide)]
  have nonzeroA : f (A : R) ≠ 0 := (A.isUnit.map f).ne_zero
  have nonzeroScale : f (fixedInfinityScale units : R) ≠ 0 :=
    ((fixedInfinityScale units).isUnit.map f).ne_zero
  have coefficientA : f (A : R) =
      (f (roots 0) - f (constant a s)) / f beta := by
    rw [valueA, map_mul, map_sub]
    apply (eq_div_iff nonzeroBeta).mpr
    calc
      (f (roots 0) - f (constant a s)) * f bi * f beta =
          (f (roots 0) - f (constant a s)) * (f beta * f bi) := by ring
      _ = _ := by rw [inverseF, mul_one]
  have distinct : f (roots 0) - f (constant a s) ≠ 0 := by
    intro zero
    apply nonzeroA
    rw [coefficientA, zero, zero_div]
  have opposite : f (constant a s) - f (roots 0) ≠ 0 :=
    sub_ne_zero.mpr (sub_ne_zero.mp distinct).symm
  let shift := f (fixedInfinityScale units : R) * f (A : R) / f lambda
  let scaleX := f (fixedInfinityScale units : R) * f (A : R) *
    (f (constant a s) - f (roots 0)) / f lambda
  let scaleY := f (fixedInfinityScale units : R) ^ 2 *
    f (A : R) ^ 5 / f (eta a) ^ 5
  have nonzeroX : scaleX ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero nonzeroScale nonzeroA) opposite) nonzeroLambda
  have nonzeroY : scaleY ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero 2 nonzeroScale) (pow_ne_zero 5 nonzeroA))
      (pow_ne_zero 5 nonzeroEta)
  have lambdaH : h lambda ≠ 0 := by
    simpa only [map_zero] using c.injective.ne nonzeroLambda
  have betaH : h beta ≠ 0 := by
    simpa only [map_zero] using c.injective.ne nonzeroBeta
  have etaH : h (eta a) ≠ 0 := by
    simpa only [map_zero] using c.injective.ne nonzeroEta
  have coefficientH : h (A : R) =
      (h (roots 0) - h (constant a s)) / h beta := by
    simpa only [map_div₀, map_sub] using congrArg c coefficientA
  obtain ⟨_, originalX, originalY⟩ :=
    fixed_infinity_original_coordinates U V (h (roots 0)) (h (constant a s))
      (h lambda) (h beta) (h (eta a)) (h (A : R))
      (h (fixedInfinityScale units : R)) betaH lambdaH etaH coefficientH
      (fraction_abscissa_sub_scalar_ne_zero P (f (constant a s)))
  have reciprocalX :
      e (algebraMap (doubleCover Q) (FractionRing (doubleCover Q)) (xcoord Q)) =
        c shift + c scaleX / (U - c (f (constant a s))) := by
    simpa only [shift, scaleX, map_mul, map_div₀, map_sub] using abscissa.trans originalX
  have reciprocalY :
      e (algebraMap (doubleCover Q) (FractionRing (doubleCover Q)) (ycoord Q)) =
        c scaleY * V / (U - c (f (constant a s))) ^ 3 := by
    simpa only [scaleY, map_mul, map_div₀, map_pow] using ordinate.trans originalY
  refine ⟨Q0, fixed_infinity_monic A (fun j => dr j * bi) units,
    fixed_infinity_degree A (fun j => dr j * bi) units, closed,
    dedekind, degree, smooth, e, constants, ?_⟩
  intro rho base_fixed root_fixed
  let sigma := registeredCoefficientSymmetry y k rho
  have fixedA : sigma.val (5 * (k : E)) = 5 * (k : E) := by
    change rho (5 * (k : E)) = _
    simp
  have fixedB : sigma.val (y : E) = (y : E) := by
    change rho (y : E) = _
    simp
  exact frey_fixed_infinity_equivariance P Q degree smooth (5 * (k : E)) (y : E)
    rootFive (registered_frey_polynomial (k : E) (y : E)) square_root
    (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr parameter_nonzero))
    e constants (f (constant a s)) shift scaleX scaleY nonzeroX nonzeroY
    reciprocalX reciprocalY sigma fixedA fixedB root_fixed (base_fixed s)

#print axioms registered_fixed_frey_equivariance

end
end BealCM.FiveFibre.IntegralTower
