import FiveFunctionFieldBaseChange
import FiveRegisteredFunctionAction
import Mathlib.FieldTheory.Normal.Basic

open scoped nonZeroDivisors
namespace BealCM.FiveFibre.InertiaSupport
noncomputable section
open IntegralTower GeometricOdd

/-- Maps from the actual quadratic function field are determined by
the coefficient field and the two original curve functions. -/
theorem curve_function_hom_ext {K T : Type*} [Field K] [CommRing T]
    (P : Polynomial K) [IsDomain (doubleCover P)]
    (α β : FractionRing (doubleCover P) →+* T)
    (coefficients : ∀ a, α (curveConstants (F := FractionRing (doubleCover P)) P a) =
      β (curveConstants (F := FractionRing (doubleCover P)) P a))
    (abscissa :
      α (algebraMap (doubleCover P) (FractionRing (doubleCover P)) (xcoord P)) =
      β (algebraMap (doubleCover P) (FractionRing (doubleCover P)) (xcoord P)))
    (ordinate :
      α (algebraMap (doubleCover P) (FractionRing (doubleCover P)) (ycoord P)) =
      β (algebraMap (doubleCover P) (FractionRing (doubleCover P)) (ycoord P))) :
    α = β := by
  apply IsLocalization.ringHom_ext ((doubleCover P)⁰)
  exact double_cover_hom_ext P
    (α.comp (algebraMap (doubleCover P) (FractionRing (doubleCover P))))
    (β.comp (algebraMap (doubleCover P) (FractionRing (doubleCover P))))
    coefficients abscissa ordinate

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Every actual coefficient-field automorphism acts on the actual
registered Frey function field and fixes its original curve coordinates. -/
theorem registered_function_field_automorphism (y k : ℤ)
    (hc : y ^ 4 % 25 = 11 ∨ y ^ 4 % 25 = 21)
    {E : Type*} [Field E]
    (f : BinaryRing (-12 * (y : ℤ_[5])) →+* E) (injective : Function.Injective f)
    (ρ : E ≃+* E) :
    let P := sextic (k : E) (-12 * (y : E))
    letI : IsDomain (doubleCover P) := registered_original_curve_domain y k hc f injective
    let F := FractionRing (doubleCover P)
    let g := algebraMap (doubleCover P) F
    let c := curveConstants (F := F) P
    ∃ Φ : F ≃+* F, (∀ a : E, Φ (c a) = c (ρ a)) ∧
      Φ (g (xcoord P)) = g (xcoord P) ∧ Φ (g (ycoord P)) = g (ycoord P) := by
  let P := sextic (k : E) (-12 * (y : E))
  have : IsDomain (doubleCover P) := registered_original_curve_domain y k hc f injective
  let F := FractionRing (doubleCover P)
  let g := algebraMap (doubleCover P) F
  let σ := registeredCoefficientSymmetry y k ρ
  let Φ := coefficientFunctionFieldAction P σ
  obtain ⟨fixed_x, fixed_y, constants⟩ := coefficient_curve_coordinates P σ
  refine ⟨Φ, ?_, ?_, ?_⟩
  · intro a
    exact (coefficient_function_field_integral P σ (scalar P a)).trans
      (congrArg g (constants a))
  · exact (coefficient_function_field_integral P σ (xcoord P)).trans (congrArg g fixed_x)
  · exact (coefficient_function_field_integral P σ (ycoord P)).trans (congrArg g fixed_y)

/-- Arbitrary compatible lifts of the coefficient action commute with
the actual function-field embedding once the original coordinates are fixed. -/
theorem function_field_action_basechange {k K : Type*} [Field k] [Field K]
    (f : k →+* K) (P : Polynomial k) (Q : Polynomial K) (polynomial : P.map f = Q)
    [IsDomain (doubleCover P)] [IsDomain (doubleCover Q)]
    (σ : k ≃+* k) (τ : K ≃+* K)
    (compatible : ∀ a, τ (f a) = f (σ a))
    (Φ : FractionRing (doubleCover P) ≃+* FractionRing (doubleCover P))
    (Ψ : FractionRing (doubleCover Q) ≃+* FractionRing (doubleCover Q))
    (source_coefficients : ∀ a,
      Φ (curveConstants (F := FractionRing (doubleCover P)) P a) =
        curveConstants (F := FractionRing (doubleCover P)) P (σ a))
    (target_coefficients : ∀ a,
      Ψ (curveConstants (F := FractionRing (doubleCover Q)) Q a) =
        curveConstants (F := FractionRing (doubleCover Q)) Q (τ a))
    (source_x : Φ (algebraMap (doubleCover P) (FractionRing (doubleCover P)) (xcoord P)) =
      algebraMap (doubleCover P) (FractionRing (doubleCover P)) (xcoord P))
    (source_y : Φ (algebraMap (doubleCover P) (FractionRing (doubleCover P)) (ycoord P)) =
      algebraMap (doubleCover P) (FractionRing (doubleCover P)) (ycoord P))
    (target_x : Ψ (algebraMap (doubleCover Q) (FractionRing (doubleCover Q)) (xcoord Q)) =
      algebraMap (doubleCover Q) (FractionRing (doubleCover Q)) (xcoord Q))
    (target_y : Ψ (algebraMap (doubleCover Q) (FractionRing (doubleCover Q)) (ycoord Q)) =
      algebraMap (doubleCover Q) (FractionRing (doubleCover Q)) (ycoord Q)) :
    (curveFunctionBaseChange f P Q polynomial).comp Φ.toRingHom =
      Ψ.toRingHom.comp (curveFunctionBaseChange f P Q polynomial) := by
  obtain ⟨base_x, base_y, base_coefficients⟩ :=
    curve_function_basechange_coordinates f P Q polynomial
  apply curve_function_hom_ext P
  · intro a
    change curveFunctionBaseChange f P Q polynomial
      (Φ (curveConstants (F := FractionRing (doubleCover P)) P a)) =
      Ψ (curveFunctionBaseChange f P Q polynomial
        (curveConstants (F := FractionRing (doubleCover P)) P a))
    rw [source_coefficients, base_coefficients, base_coefficients,
      target_coefficients, compatible]
  · change curveFunctionBaseChange f P Q polynomial
      (Φ (algebraMap (doubleCover P) (FractionRing (doubleCover P)) (xcoord P))) =
      Ψ (curveFunctionBaseChange f P Q polynomial
        (algebraMap (doubleCover P) (FractionRing (doubleCover P)) (xcoord P)))
    rw [source_x, base_x, target_x]
  · change curveFunctionBaseChange f P Q polynomial
      (Φ (algebraMap (doubleCover P) (FractionRing (doubleCover P)) (ycoord P))) =
      Ψ (curveFunctionBaseChange f P Q polynomial
        (algebraMap (doubleCover P) (FractionRing (doubleCover P)) (ycoord P)))
    rw [source_y, base_y, target_y]

/-- An actual normal lift preserves the given integral inertia action
and its restriction to the finite coefficient field. -/
theorem coefficient_normal_lift {R K E Ω : Type*}
    [CommRing R] [Field K] [Field E] [Field Ω]
    [Algebra K E] [Algebra E Ω] [Algebra K Ω] [IsScalarTower K E Ω] [Normal K Ω]
    (j : R →+* E) (σ : R ≃+* R) (ρ : E ≃ₐ[K] E)
    (integral : ∀ r, ρ (j r) = j (σ r)) :
    ∃ lift : Ω ≃ₐ[K] Ω,
      (∀ e, lift (algebraMap E Ω e) = algebraMap E Ω (ρ e)) ∧
      ∀ r, lift (algebraMap E Ω (j r)) = algebraMap E Ω (j (σ r)) := by
  let lift : Ω ≃ₐ[K] Ω := ρ.liftNormal Ω
  refine ⟨lift, (fun e => AlgEquiv.liftNormal_commutes ρ Ω e), ?_⟩
  intro r
  rw [AlgEquiv.liftNormal_commutes, integral]

#print axioms curve_function_hom_ext
#print axioms registered_function_field_automorphism
#print axioms function_field_action_basechange
#print axioms coefficient_normal_lift

end
end BealCM.FiveFibre.InertiaSupport
