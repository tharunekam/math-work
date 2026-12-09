import FiveGeometricFunctionAction
import FiveFunctionFieldTorsionAction

namespace BealCM.FiveFibre.InertiaSupport
noncomputable section
open IntegralTower GeometricOdd

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- A registered finite coefficient automorphism lifts normally to the
chosen geometric coefficient field. Its genuine Frey function-field
action commutes with the canonical quadratic function-field embedding. -/
theorem registered_geometric_function_lift
    (y k : ℤ) (hc : y ^ 4 % 25 = 11 ∨ y ^ 4 % 25 = 21)
    {K₀ K Ω : Type*} [Field K₀] [Field K] [Field Ω]
    [Algebra K₀ K] [Algebra K Ω] [Algebra K₀ Ω]
    [IsScalarTower K₀ K Ω] [Normal K₀ Ω]
    (f : BinaryRing (-12 * (y : ℤ_[5])) →+* K) (injective : Function.Injective f)
    (ρ : K ≃ₐ[K₀] K) :
    let P := sextic (k : K) (-12 * (y : K))
    let PΩ := sextic (k : Ω) (-12 * (y : Ω))
    letI : IsDomain (doubleCover P) := registered_original_curve_domain y k hc f injective
    letI : IsDomain (doubleCover PΩ) := registered_original_curve_domain y k hc
      ((algebraMap K Ω).comp f) ((algebraMap K Ω).injective.comp injective)
    let F := FractionRing (doubleCover P)
    let G := FractionRing (doubleCover PΩ)
    let c := curveConstants (F := F) P
    let cΩ := curveConstants (F := G) PΩ
    letI : Algebra K F := c.toAlgebra
    letI : Algebra Ω G := cΩ.toAlgebra
    letI : Algebra K G := (cΩ.comp (algebraMap K Ω)).toAlgebra
    let polynomial : P.map (algebraMap K Ω) = PΩ := by simp [P, PΩ, sextic]
    ∀ Φ : F ≃+* F,
      (∀ a, Φ (c a) = c (ρ a)) →
      Φ (algebraMap (doubleCover P) F (xcoord P)) =
        algebraMap (doubleCover P) F (xcoord P) →
      Φ (algebraMap (doubleCover P) F (ycoord P)) =
        algebraMap (doubleCover P) F (ycoord P) →
      ∃ lift : Ω ≃ₐ[K₀] Ω,
        (∀ a, lift (algebraMap K Ω a) = algebraMap K Ω (ρ a)) ∧
        ∃ ψ : F →ₐ[K] G,
          ψ.toRingHom = curveFunctionBaseChange (algebraMap K Ω) P PΩ polynomial ∧
          ∃ Ψ : G ≃+* G,
            (∀ a, Ψ (cΩ a) = cΩ (lift a)) ∧
            Ψ (algebraMap (doubleCover PΩ) G (xcoord PΩ)) =
              algebraMap (doubleCover PΩ) G (xcoord PΩ) ∧
            Ψ (algebraMap (doubleCover PΩ) G (ycoord PΩ)) =
              algebraMap (doubleCover PΩ) G (ycoord PΩ) ∧
            ∀ z, ψ (Φ z) = Ψ (ψ z) := by
  let P := sextic (k : K) (-12 * (y : K))
  let PΩ := sextic (k : Ω) (-12 * (y : Ω))
  have : IsDomain (doubleCover P) := registered_original_curve_domain y k hc f injective
  have : IsDomain (doubleCover PΩ) := registered_original_curve_domain y k hc
    ((algebraMap K Ω).comp f) ((algebraMap K Ω).injective.comp injective)
  let F := FractionRing (doubleCover P)
  let G := FractionRing (doubleCover PΩ)
  let c := curveConstants (F := F) P
  let cΩ := curveConstants (F := G) PΩ
  let : Algebra K F := c.toAlgebra
  let : Algebra Ω G := cΩ.toAlgebra
  let : Algebra K G := (cΩ.comp (algebraMap K Ω)).toAlgebra
  have polynomial : P.map (algebraMap K Ω) = PΩ := by simp [P, PΩ, sextic]
  intro Φ field_coefficients fixed_x fixed_y
  let lift : Ω ≃ₐ[K₀] Ω := ρ.liftNormal Ω
  have coefficient_compatible (a : K) :
      lift (algebraMap K Ω a) = algebraMap K Ω (ρ a) :=
    AlgEquiv.liftNormal_commutes ρ Ω a
  let ψring := curveFunctionBaseChange (algebraMap K Ω) P PΩ polynomial
  have base_coordinates := curve_function_basechange_coordinates
    (algebraMap K Ω) P PΩ polynomial
  let ψ : F →ₐ[K] G :=
    { ψring with
      commutes' := fun a => base_coordinates.2.2 a }
  obtain ⟨Ψ, geometric_coefficients, geometric_x, geometric_y⟩ :=
    registered_function_field_automorphism y k hc
      ((algebraMap K Ω).comp f) ((algebraMap K Ω).injective.comp injective)
      lift.toRingEquiv
  have square := function_field_action_basechange (algebraMap K Ω) P PΩ polynomial
    ρ.toRingEquiv lift.toRingEquiv coefficient_compatible Φ Ψ
    field_coefficients geometric_coefficients fixed_x fixed_y geometric_x geometric_y
  exact ⟨lift, coefficient_compatible, ψ, rfl, Ψ, geometric_coefficients,
    geometric_x, geometric_y, fun z => RingHom.congr_fun square z⟩

#print axioms registered_geometric_function_lift

end
end BealCM.FiveFibre.InertiaSupport
