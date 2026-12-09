import FiveCompleteSupportReduction
import FiveRegisteredReductionSquares
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

open Polynomial

namespace BealCM.FiveFibre.IntegralTower
noncomputable section
open GeometricOdd InertiaSupport CommonOpen

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Every finite Galois support extension of the registered coefficient
field carries the actual Frey common-open model and its two geometric
inertia reduction squares. The base square root of minus one, complete
integral model, embeddings and all actions are constructed here. -/
theorem registered_geometric_support_reduction (y k : ℤ)
    (hc : y ^ 4 % 25 = 11 ∨ y ^ 4 % 25 = 21) :
    ∃ (i : ℤ_[5]) (hi : i ^ 2 = -1),
    let a := -12 * (y : ℤ_[5])
    let A := BinaryRing a
    letI : IsDomain A := registered_integral_domain y hc
    let F := FractionRing A
    letI : Algebra ℤ_[5] F :=
      ((algebraMap A F).comp (algebraMap ℤ_[5] A)).toAlgebra
    let f₀ := algebraMap A F
    let π := (f₀ (betaB a - constant a a)) ^ 2 / (f₀ (eta a)) ^ 3
    let S := Algebra.adjoin A ({π} : Set F)
    ∃ groundAlgebra : Algebra ℚ_[5] F, letI := groundAlgebra
      IsScalarTower ℤ_[5] ℚ_[5] F ∧ FiniteDimensional ℚ_[5] F ∧
      ∀ (E : Type*) [Field E] [Algebra F E] [Algebra ℚ_[5] E]
        [IsScalarTower ℚ_[5] F E] [FiniteDimensional ℚ_[5] E] [IsGalois ℚ_[5] E],
        letI : Algebra S E := ((algebraMap F E).comp (algebraMap S F)).toAlgebra
        let B := integralClosure S E
        ∃ dvr : IsDiscreteValuationRing B, letI := dvr
          IsFractionRing B E ∧ IsAdicComplete (IsLocalRing.maximalIdeal B) B ∧
          let κ := IsLocalRing.ResidueField B
          ∃ characteristic : CharP κ 5, letI := characteristic
            let Ω := AlgebraicClosure κ
            letI : CharP Ω 5 :=
              charP_of_injective_ringHom (algebraMap κ Ω).injective 5
            let red := (algebraMap κ Ω).comp (Ideal.Quotient.mk (IsLocalRing.maximalIdeal B))
            let jA := (algebraMap S B).comp (algebraMap A S)
            let jB := algebraMap B E
            ∃ injectiveA : Function.Injective jA, ∃ injectiveB : Function.Injective jB,
              let P := sextic (k : E) (-12 * (y : E))
              letI : IsDomain (doubleCover P) := registered_original_curve_domain
                y k hc (jB.comp jA) (injectiveB.comp injectiveA)
              let G := FractionRing (doubleCover P)
              let g := algebraMap (doubleCover P) G
              let c := curveConstants (F := G) P
              letI : Algebra E G := c.toAlgebra
              let f := c.comp jB
              let h := f.comp jA
              let U := g (xcoord P)
              let W := g (ycoord P)
              let lambda := zetaB a - 1
              ∃ (r₀ : A) (unit : Aˣ) (V : Fin 4 → Aˣ),
                let x := (U - h r₀) / h (lambda * betaB a)
                let v := W / h (eta a ^ 5 * betaB a ^ 3)
                let L : Bˣ := Units.map jA (oddScale unit V)
                let X := f (L : B) / x
                let Y := f (L : B) ^ 2 * v / x ^ 3
                let M := (oddBranch lambda unit V).map jA
                M.map red = Polynomial.X ^ 5 - Polynomial.X ∧
                Y ^ 2 = (M.map f).eval X ∧ Y ≠ 0 ∧ Transcendental E X ∧
                ∃ (T Q : E ≃ₐ[ℚ_[5]] E)
                  (q : openChart f X Y →+* closedOpen Ω)
                  (χT χQ : openChart f X Y ≃+* openChart f X Y)
                  (ΦT ΦQ : G ≃+* G),
                  (∀ b, q (coefficientMap f X Y b) =
                    coefficientMap (closedConstants Ω) (closedX Ω) (closedY Ω) (red b)) ∧
                  q (abscissa f X Y) =
                    abscissa (closedConstants Ω) (closedX Ω) (closedY Ω) ∧
                  q ⟨Y, ordinate_mem f X Y⟩ = ⟨closedY Ω,
                    ordinate_mem (closedConstants Ω) (closedX Ω) (closedY Ω)⟩ ∧
                  (∀ e, ΦT (c e) = c (T e)) ∧
                  (∀ e, ΦQ (c e) = c (Q e)) ∧
                  ΦT U = U ∧ ΦT W = W ∧ ΦQ U = U ∧ ΦQ W = W ∧
                  (∀ s, ((χT s : openChart f X Y) : G) = ΦT s) ∧
                  (∀ s, ((χQ s : openChart f X Y) : G) = ΦQ s) ∧
                  (∃ m n : ℕ, 0 < m ∧ 0 < n ∧ ΦT ^ m = 1 ∧ ΦQ ^ n = 1) ∧
                  q.comp χT.toRingHom = (conjugatedWildOpen Ω).toRingHom.comp q ∧
                  ∃ square : (-red (jA (constant a i))) ^ 2 = -1,
                    q.comp χQ.toRingHom =
                      (conjugatedTameOpen Ω (-red (jA (constant a i))) square).toRingHom.comp q := by
  obtain ⟨i, hi, _⟩ := base_sqrt_neg_one
  refine ⟨i, hi, ?_⟩
  let a := -12 * (y : ℤ_[5])
  let A := BinaryRing a
  haveI : IsDomain A := registered_integral_domain y hc
  let F := FractionRing A
  letI : Algebra ℤ_[5] F :=
    ((algebraMap A F).comp (algebraMap ℤ_[5] A)).toAlgebra
  let f₀ := algebraMap A F
  let π := (f₀ (betaB a - constant a a)) ^ 2 / (f₀ (eta a)) ^ 3
  let S := Algebra.adjoin A ({π} : Set F)
  obtain ⟨groundAlgebra, tower, finite, support⟩ :=
    registered_complete_support_reduction_data y hc i hi
  letI : Algebra ℚ_[5] F := groundAlgebra
  refine ⟨groundAlgebra, tower, finite, ?_⟩
  intro E field algebraFE algebraKE scalarTower finiteE galoisE
  letI : Algebra S E := ((algebraMap F E).comp (algebraMap S F)).toAlgebra
  let B := integralClosure S E
  obtain ⟨dvrB, fractionB, completeB, characteristic, injectiveA, injectiveB,
    T, Q, σT, σQ, integralT, integralQ, originalT, originalQ, inertiaT, inertiaQ,
    m, n, positiveT, positiveQ, orderT, orderQ⟩ := support E
  haveI : IsDiscreteValuationRing B := dvrB
  let κ := IsLocalRing.ResidueField B
  haveI : CharP κ 5 := characteristic
  let Ω := AlgebraicClosure κ
  haveI : CharP Ω 5 := charP_of_injective_ringHom (algebraMap κ Ω).injective 5
  let red := (algebraMap κ Ω).comp (Ideal.Quotient.mk (IsLocalRing.maximalIdeal B))
  let jA := (algebraMap S B).comp (algebraMap A S)
  let jB := algebraMap B E
  have residueT (b : B) : red (σT b) = red b :=
    congrArg (algebraMap κ Ω) (inertiaT b)
  have residueQ (b : B) : red (σQ b) = red b :=
    congrArg (algebraMap κ Ω) (inertiaQ b)
  obtain ⟨r₀, unit, V, reduced, equation, nonzero, transcendental, q, χT, χQ, ΦT, ΦQ,
    _, coefficients, reduceX, reduceY, fieldT, fieldQ, fixTU, fixTW, fixQU, fixQW,
    finiteT, finiteQ, restrictionT, restrictionQ, wild_square, square, tame_square⟩ :=
    registered_common_open_reduction_squares y k hc i hi
      jA jB injectiveA injectiveB red σT σQ T.toRingEquiv Q.toRingEquiv
      integralT integralQ originalT originalQ residueT residueQ
      m n positiveT positiveQ orderT orderQ
  exact ⟨dvrB, fractionB, completeB, characteristic, injectiveA, injectiveB,
    r₀, unit, V, reduced, equation, nonzero, transcendental, T, Q, q, χT, χQ, ΦT, ΦQ,
    coefficients, reduceX, reduceY, fieldT, fieldQ, fixTU, fixTW, fixQU, fixQW,
    restrictionT, restrictionQ, ⟨m, n, positiveT, positiveQ, finiteT, finiteQ⟩,
    wild_square, square, tame_square⟩

#print axioms registered_geometric_support_reduction

end
end BealCM.FiveFibre.IntegralTower
