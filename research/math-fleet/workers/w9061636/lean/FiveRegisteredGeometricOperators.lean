import FiveRegisteredGeometricPair
import FiveRegisteredReductionSquares
import FiveGeometricGoodFamily
import FiveRegisteredPrimeTorsion

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.IntegralTower
noncomputable section
open GeometricOdd InertiaSupport CommonOpen LocalizedTorsion

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The actual registered coefficient generators and their residue-trivial
integral lifts give genuine geometric Frey-curve torsion operators.
The generic action, its reduction, and all inertia relations are
constructed from the same reciprocal model. -/
theorem registered_geometric_operators
    (y k : ℤ) (hc : y ^ 4 % 25 = 11 ∨ y ^ 4 % 25 = 21)
    (i : ℤ_[5]) (hi : i ^ 2 = -1)
    {B E Ωg Ωc : Type*}
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [IsAdicComplete (IsLocalRing.maximalIdeal B) B]
    [Finite (IsLocalRing.ResidueField B)] [CharP (IsLocalRing.ResidueField B) 5]
    [Field E] [CharZero E] [Algebra B E] [IsFractionRing B E] [Algebra ℚ_[5] E]
    [Field Ωg] [Algebra E Ωg] [Algebra.IsAlgebraic E Ωg] [IsAlgClosed Ωg]
    [Algebra ℚ_[5] Ωg] [IsScalarTower ℚ_[5] E Ωg] [Normal ℚ_[5] Ωg]
    [Field Ωc] [Algebra (IsLocalRing.ResidueField B) Ωc]
    [Algebra.IsAlgebraic (IsLocalRing.ResidueField B) Ωc] [IsAlgClosed Ωc] [CharP Ωc 5]
    (jA : BinaryRing (-12 * (y : ℤ_[5])) →+* B)
    (injectiveA : Function.Injective jA)
    (T Q : E ≃ₐ[ℚ_[5]] E) (σT σQ : B ≃+* B)
    (integralT : ∀ b, T (algebraMap B E b) = algebraMap B E (σT b))
    (integralQ : ∀ b, Q (algebraMap B E b) = algebraMap B E (σQ b))
    (originalT : ∀ a, σT (jA a) =
      jA (wildAutomorphism (-12 * (y : ℤ_[5])) a))
    (originalQ : ∀ a, σQ (jA a) =
      jA (tameAutomorphism (-12 * (y : ℤ_[5])) i hi a))
    (inertiaT : ∀ b, IsLocalRing.residue B (σT b) = IsLocalRing.residue B b)
    (inertiaQ : ∀ b, IsLocalRing.residue B (σQ b) = IsLocalRing.residue B b)
    (m n : ℕ) (positiveT : 0 < m) (positiveQ : 0 < n)
    (orderT : T.toRingEquiv ^ m = 1) (orderQ : Q.toRingEquiv ^ n = 1)
    (p : ℕ) (prime : p.Prime) (bound : 113 ≤ p) :
    let a := -12 * (y : ℤ_[5])
    let R := BinaryRing a
    let lambda := zetaB a - 1
    let jB := algebraMap B E
    let P := sextic (k : E) (-12 * (y : E))
    let PΩ := sextic (k : Ωg) (-12 * (y : Ωg))
    letI : IsDomain (doubleCover P) := registered_original_curve_domain
      y k hc (jB.comp jA) ((IsFractionRing.injective B E).comp injectiveA)
    letI : IsDomain (doubleCover PΩ) := registered_original_curve_domain
      y k hc ((algebraMap E Ωg).comp (jB.comp jA))
        ((algebraMap E Ωg).injective.comp ((IsFractionRing.injective B E).comp injectiveA))
    let F := FractionRing (doubleCover P)
    let G := FractionRing (doubleCover PΩ)
    let c := curveConstants (F := F) P
    let cΩ := curveConstants (F := G) PΩ
    letI : Algebra E F := c.toAlgebra
    letI : Algebra Ωg G := cΩ.toAlgebra
    letI : Algebra E G := (cΩ.comp (algebraMap E Ωg)).toAlgebra
    let polynomial : P.map (algebraMap E Ωg) = PΩ := by simp [P, PΩ, sextic]
    let f := c.comp jB
    let h := f.comp jA
    let U := algebraMap (doubleCover P) F (xcoord P)
    let W := algebraMap (doubleCover P) F (ycoord P)
    ∃ (r₀ : R) (unit : Rˣ) (V : Fin 4 → Rˣ),
      let x := (U - h r₀) / h (lambda * betaB a)
      let v := W / h (eta a ^ 5 * betaB a ^ 3)
      let L : Bˣ := Units.map jA (oddScale unit V)
      let X := f (L : B) / x
      let Y := f (L : B) ^ 2 * v / x ^ 3
      let M := (oddBranch lambda unit V).map jA
      ∃ model : M.map (IsLocalRing.residue B) = Polynomial.X ^ 5 - Polynomial.X,
        let roots : Fin 5 → B := fun j => jA (oddRoots lambda unit V j)
        let factor : M = ∏ j : Fin 5, Polynomial.X - C (roots j) := by
          simp only [M, oddBranch, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
        let j := (algebraMap E Ωg).comp jB
        let red := (algebraMap (IsLocalRing.ResidueField B) Ωc).comp (IsLocalRing.residue B)
        letI : IsDedekindDomain (doubleCover (M.map j)) := by
          simpa only [Polynomial.map_map] using
            geometric_split_model_dedekind (K := E) (Ω := Ωg) M model roots factor
        letI : IsDedekindDomain (doubleCover (M.map red)) :=
          closed_model_dedekind _ (geometric_residue_model (Ωc := Ωc) M model)
        let H := geometricHorizontalClasses (K := E) (Ωg := Ωg) (Ωc := Ωc) M model
        ∃ liftT liftQ : Ωg ≃ₐ[ℚ_[5]] Ωg,
          (∀ e, liftT (algebraMap E Ωg e) = algebraMap E Ωg (T e)) ∧
          (∀ e, liftQ (algebraMap E Ωg e) = algebraMap E Ωg (Q e)) ∧
          ∃ ψ : F →ₐ[E] G,
            ψ.toRingHom = curveFunctionBaseChange (algebraMap E Ωg) P PΩ polynomial ∧
            ∃ ΨT ΨQ : G ≃+* G,
              (∀ e, ΨT (cΩ e) = cΩ (liftT e)) ∧
              (∀ e, ΨQ (cΩ e) = cΩ (liftQ e)) ∧
              ΨT (algebraMap (doubleCover PΩ) G (xcoord PΩ)) =
                algebraMap (doubleCover PΩ) G (xcoord PΩ) ∧
              ΨT (algebraMap (doubleCover PΩ) G (ycoord PΩ)) =
                algebraMap (doubleCover PΩ) G (ycoord PΩ) ∧
              ΨQ (algebraMap (doubleCover PΩ) G (xcoord PΩ)) =
                algebraMap (doubleCover PΩ) G (xcoord PΩ) ∧
              ΨQ (algebraMap (doubleCover PΩ) G (ycoord PΩ)) =
                algebraMap (doubleCover PΩ) G (ycoord PΩ) ∧
              ∃ generic_equation :
                  (ψ Y) ^ 2 = ((M.map j).map cΩ).eval (ψ X),
                ∃ generic_injective : Function.Injective
                    (curveOpenMap cΩ (M.map j) (ψ X) (ψ Y) generic_equation),
                  let S := openChart cΩ (ψ X) (ψ Y)
                  ∃ dedekind : IsDedekindDomain S, letI := dedekind
                    ∃ genericT genericQ : S ≃+* S,
                      ∃ wild tame : powerTorsion H p →* powerTorsion H p,
                        (∀ z, ((genericT z : S) : G) = ΨT z) ∧
                        (∀ z, ((genericQ z : S) : G) = ΨQ z) ∧
                        (∀ z,
                          classMap (curveOpenMap cΩ (M.map j) (ψ X) (ψ Y)
                            generic_equation) generic_injective (wild z).val.val =
                          classEquiv genericT
                            (classMap (curveOpenMap cΩ (M.map j) (ψ X) (ψ Y)
                              generic_equation) generic_injective z.val.val)) ∧
                        (∀ z,
                          classMap (curveOpenMap cΩ (M.map j) (ψ X) (ψ Y)
                            generic_equation) generic_injective (tame z).val.val =
                          classEquiv genericQ
                            (classMap (curveOpenMap cΩ (M.map j) (ψ X) (ψ Y)
                              generic_equation) generic_injective z.val.val)) ∧
                        let Tw := geometricTorsionLinearAction M model p wild
                        let Tq := geometricTorsionLinearAction M model p tame
                        Tw ^ 4 + Tw ^ 3 + Tw ^ 2 + Tw + 1 = 0 ∧
                          Tw * Tq * Tw = Tq ∧ Tq ^ 2 = -1 := by
  let a := -12 * (y : ℤ_[5])
  let R := BinaryRing a
  let lambda := zetaB a - 1
  let jB := algebraMap B E
  let P := sextic (k : E) (-12 * (y : E))
  let PΩ := sextic (k : Ωg) (-12 * (y : Ωg))
  have injectiveB : Function.Injective jB := IsFractionRing.injective B E
  have : IsDomain (doubleCover P) := registered_original_curve_domain
    y k hc (jB.comp jA) (injectiveB.comp injectiveA)
  have : IsDomain (doubleCover PΩ) := registered_original_curve_domain
    y k hc ((algebraMap E Ωg).comp (jB.comp jA))
      ((algebraMap E Ωg).injective.comp (injectiveB.comp injectiveA))
  let F := FractionRing (doubleCover P)
  let G := FractionRing (doubleCover PΩ)
  let c := curveConstants (F := F) P
  let cΩ := curveConstants (F := G) PΩ
  let : Algebra E F := c.toAlgebra
  let : Algebra Ωg G := cΩ.toAlgebra
  let : Algebra E G := (cΩ.comp (algebraMap E Ωg)).toAlgebra
  have : IsScalarTower E Ωg G := IsScalarTower.of_algebraMap_eq' rfl
  let f := c.comp jB
  let h := f.comp jA
  let U := algebraMap (doubleCover P) F (xcoord P)
  let W := algebraMap (doubleCover P) F (ycoord P)
  let red := (algebraMap (IsLocalRing.ResidueField B) Ωc).comp (IsLocalRing.residue B)
  have residueT (b : B) : red (σT b) = red b :=
    congrArg (algebraMap (IsLocalRing.ResidueField B) Ωc) (inertiaT b)
  have residueQ (b : B) : red (σQ b) = red b :=
    congrArg (algebraMap (IsLocalRing.ResidueField B) Ωc) (inertiaQ b)
  obtain ⟨r₀, unit, V, reduced, equation, nonzero, transcendental, q, χT, χQ, ΦT, ΦQ,
    _onto, coefficients, reduceX, reduceY, fieldT, fieldQ, fixTU, fixTW, fixQU, fixQW,
    _finiteT, _finiteQ, restrictionT, restrictionQ, wild_square, square, tame_square⟩ :=
    registered_common_open_reduction_squares y k hc i hi jA jB injectiveA injectiveB red
      σT σQ T.toRingEquiv Q.toRingEquiv integralT integralQ originalT originalQ
      residueT residueQ m n positiveT positiveQ orderT orderQ
  let x := (U - h r₀) / h (lambda * betaB a)
  let v := W / h (eta a ^ 5 * betaB a ^ 3)
  let L : Bˣ := Units.map jA (oddScale unit V)
  let X := f (L : B) / x
  let Y := f (L : B) ^ 2 * v / x ^ 3
  let M := (oddBranch lambda unit V).map jA
  have model : M.map (IsLocalRing.residue B) = Polynomial.X ^ 5 - Polynomial.X := by
    apply Polynomial.map_injective (algebraMap (IsLocalRing.ResidueField B) Ωc)
      (algebraMap (IsLocalRing.ResidueField B) Ωc).injective
    simpa only [Polynomial.map_map, Polynomial.map_sub, Polynomial.map_pow, map_X] using reduced
  let roots : Fin 5 → B := fun j => jA (oddRoots lambda unit V j)
  have factor : M = ∏ j : Fin 5, Polynomial.X - C (roots j) := by
    simp only [M, oddBranch, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
  have monic : M.Monic := (oddBranch_monic lambda unit V).map jA
  have degree : M.natDegree = 5 :=
    ((oddBranch_monic lambda unit V).natDegree_map jA).trans
      (oddBranch_degree lambda unit V)
  let j := (algebraMap E Ωg).comp jB
  have : IsDedekindDomain (doubleCover (M.map j)) := by
    simpa only [Polynomial.map_map] using
      geometric_split_model_dedekind (K := E) (Ω := Ωg) M model roots factor
  have : IsDedekindDomain (doubleCover (M.map red)) :=
    closed_model_dedekind _ (geometric_residue_model (Ωc := Ωc) M model)
  obtain ⟨liftT, liftQ, coefficientT, coefficientQ, ψ, canonical, ΨT, ΨQ,
    geometricT, geometricQ, geometricTX, geometricTY, geometricQX, geometricQY,
    compatibleT, compatibleQ⟩ :=
    registered_geometric_function_pair y k hc (jB.comp jA)
      (injectiveB.comp injectiveA) T Q ΦT ΦQ fieldT fieldQ fixTU fixTW fixQU fixQW
  have integral_fieldT (b : B) : ΦT (c (jB b)) = c (jB (σT b)) := by
    rw [fieldT, integralT]
  have integral_fieldQ (b : B) : ΦQ (c (jB b)) = c (jB (σQ b)) := by
    rw [fieldQ, integralQ]
  obtain ⟨odd, order_unit⟩ := registered_prime_torsion_conditions (R := B) p prime bound
  obtain ⟨generic_equation, generic_injective, dedekind, genericT, genericQ,
    wild, tame, imageT, imageQ, classT, classQ, _specializeT, _specializeQ, relations⟩ :=
    function_field_inertia_pair ψ M monic degree model X Y equation nonzero transcendental
      ΦT ΦQ ΨT ΨQ compatibleT compatibleQ σT σQ integral_fieldT integral_fieldQ
      liftT.toRingEquiv liftQ.toRingEquiv geometricT geometricQ
      χT χQ restrictionT restrictionQ q coefficients reduceX reduceY
      (-red (jA (constant a i))) square wild_square tame_square roots factor p order_unit odd
  exact ⟨r₀, unit, V, model, liftT, liftQ, coefficientT, coefficientQ, ψ, canonical,
    ΨT, ΨQ, geometricT, geometricQ, geometricTX, geometricTY, geometricQX, geometricQY,
    generic_equation, generic_injective, dedekind, genericT, genericQ, wild, tame,
    imageT, imageQ, classT, classQ, relations⟩

#print axioms registered_geometric_operators

end
end BealCM.FiveFibre.IntegralTower
