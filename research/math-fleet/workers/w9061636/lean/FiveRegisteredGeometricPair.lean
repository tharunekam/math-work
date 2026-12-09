import FiveRegisteredGeometricLift
import FiveFunctionFieldInertiaPair

namespace BealCM.FiveFibre.InertiaSupport
noncomputable section
open IntegralTower GeometricOdd CommonOpen

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The two registered coefficient generators have actual normal
lifts whose Frey function-field actions use the same canonical
geometric embedding and preserve the original coordinates. -/
theorem registered_geometric_function_pair
    (y k : ℤ) (hc : y ^ 4 % 25 = 11 ∨ y ^ 4 % 25 = 21)
    {K₀ K Ω : Type*} [Field K₀] [Field K] [Field Ω]
    [Algebra K₀ K] [Algebra K Ω] [Algebra K₀ Ω]
    [IsScalarTower K₀ K Ω] [Normal K₀ Ω]
    (f : BinaryRing (-12 * (y : ℤ_[5])) →+* K) (injective : Function.Injective f)
    (ρT ρQ : K ≃ₐ[K₀] K) :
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
    ∀ ΦT ΦQ : F ≃+* F,
      (∀ a, ΦT (c a) = c (ρT a)) →
      (∀ a, ΦQ (c a) = c (ρQ a)) →
      ΦT (algebraMap (doubleCover P) F (xcoord P)) =
        algebraMap (doubleCover P) F (xcoord P) →
      ΦT (algebraMap (doubleCover P) F (ycoord P)) =
        algebraMap (doubleCover P) F (ycoord P) →
      ΦQ (algebraMap (doubleCover P) F (xcoord P)) =
        algebraMap (doubleCover P) F (xcoord P) →
      ΦQ (algebraMap (doubleCover P) F (ycoord P)) =
        algebraMap (doubleCover P) F (ycoord P) →
      ∃ liftT liftQ : Ω ≃ₐ[K₀] Ω,
        (∀ a, liftT (algebraMap K Ω a) = algebraMap K Ω (ρT a)) ∧
        (∀ a, liftQ (algebraMap K Ω a) = algebraMap K Ω (ρQ a)) ∧
        ∃ ψ : F →ₐ[K] G,
          ψ.toRingHom = curveFunctionBaseChange (algebraMap K Ω) P PΩ polynomial ∧
          ∃ ΨT ΨQ : G ≃+* G,
            (∀ a, ΨT (cΩ a) = cΩ (liftT a)) ∧
            (∀ a, ΨQ (cΩ a) = cΩ (liftQ a)) ∧
            ΨT (algebraMap (doubleCover PΩ) G (xcoord PΩ)) =
              algebraMap (doubleCover PΩ) G (xcoord PΩ) ∧
            ΨT (algebraMap (doubleCover PΩ) G (ycoord PΩ)) =
              algebraMap (doubleCover PΩ) G (ycoord PΩ) ∧
            ΨQ (algebraMap (doubleCover PΩ) G (xcoord PΩ)) =
              algebraMap (doubleCover PΩ) G (xcoord PΩ) ∧
            ΨQ (algebraMap (doubleCover PΩ) G (ycoord PΩ)) =
              algebraMap (doubleCover PΩ) G (ycoord PΩ) ∧
            (∀ z, ψ (ΦT z) = ΨT (ψ z)) ∧
            ∀ z, ψ (ΦQ z) = ΨQ (ψ z) := by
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
  intro ΦT ΦQ coefficientsT coefficientsQ fixedTX fixedTY fixedQX fixedQY
  obtain ⟨liftT, restrictionT, ψT, canonicalT, ΨT,
    geometricT, geometricTX, geometricTY, squareT⟩ :=
    registered_geometric_function_lift y k hc f injective ρT ΦT
      coefficientsT fixedTX fixedTY
  obtain ⟨liftQ, restrictionQ, ψQ, canonicalQ, ΨQ,
    geometricQ, geometricQX, geometricQY, squareQ⟩ :=
    registered_geometric_function_lift y k hc f injective ρQ ΦQ
      coefficientsQ fixedQX fixedQY
  have same_embedding : ψQ = ψT := by
    apply AlgHom.ext
    intro z
    exact RingHom.congr_fun (canonicalQ.trans canonicalT.symm) z
  subst ψQ
  exact ⟨liftT, liftQ, restrictionT, restrictionQ, ψT, canonicalT, ΨT, ΨQ,
    geometricT, geometricQ, geometricTX, geometricTY, geometricQX, geometricQY,
    squareT, squareQ⟩

#print axioms registered_geometric_function_pair

end
end BealCM.FiveFibre.InertiaSupport
