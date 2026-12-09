import FiveRegisteredOriginalCurve
import FiveCurveFunctionEquation

namespace BealCM.FiveFibre.InertiaSupport
noncomputable section
open IntegralTower GeometricOdd

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- An actual finite coefficient-field automorphism gives an actual
finite-order automorphism of the registered Frey function field. Both
original curve functions are fixed, and every coefficient transforms by
the given field automorphism. -/
theorem registered_function_field_action (y k : ℤ)
    (hc : y ^ 4 % 25 = 11 ∨ y ^ 4 % 25 = 21)
    {E : Type*} [Field E]
    (f : BinaryRing (-12 * (y : ℤ_[5])) →+* E) (injective : Function.Injective f)
    (ρ : E ≃+* E) (n : ℕ) (order : ρ ^ n = 1) :
    let P := sextic (k : E) (-12 * (y : E))
    letI : IsDomain (doubleCover P) := registered_original_curve_domain y k hc f injective
    let F := FractionRing (doubleCover P)
    let g := algebraMap (doubleCover P) F
    let c := curveConstants (F := F) P
    ∃ Φ : F ≃+* F,
      (∀ a : E, Φ (c a) = c (ρ a)) ∧
      Φ (g (xcoord P)) = g (xcoord P) ∧
      Φ (g (ycoord P)) = g (ycoord P) ∧ Φ ^ n = 1 := by
  let P := sextic (k : E) (-12 * (y : E))
  haveI : IsDomain (doubleCover P) := registered_original_curve_domain y k hc f injective
  let F := FractionRing (doubleCover P)
  let g := algebraMap (doubleCover P) F
  let c := curveConstants (F := F) P
  let σ := registeredCoefficientSymmetry y k ρ
  let Φ := coefficientFunctionFieldAction P σ
  obtain ⟨x, ycoord_fixed, constants⟩ := coefficient_curve_coordinates P σ
  refine ⟨Φ, ?_, ?_, ?_, coefficient_function_field_order P σ n order⟩
  · intro a
    exact (coefficient_function_field_integral P σ (scalar P a)).trans
      (congrArg g (constants a))
  · exact (coefficient_function_field_integral P σ (xcoord P)).trans (congrArg g x)
  · exact (coefficient_function_field_integral P σ (ycoord P)).trans
      (congrArg g ycoord_fixed)

#print axioms registered_function_field_action
end
end BealCM.FiveFibre.InertiaSupport
