
namespace ProfiniteDomain.PointBounds

universe u

open Polynomial ProfiniteDomain.GenericLine
open scoped Classical
noncomputable section

/-- The literal plane polynomial associated to one scaled line. -/
def scaledLinePlanePolynomial {k F : Type*} [Field k] [Field F] [Algebra k F] {n : ℕ}
    (P : Polynomial (MvPolynomial (Fin (n + 1)) k))
    (c : Fin n → Fˣ) (a b : Fin n → F) : MvPolynomial (Fin 2) F :=
  Bivariate.equivMvPolynomial F
    (P.map (MvPolynomial.aeval (genericLinePolynomialCoordinates
      (fun i j => scaledParameterVector (c, a, b) (i, j)))).toRingHom)

/-- Evaluation of that plane equation agrees with the actual line fiber equation. -/
theorem eval_scaledLinePlanePolynomial {k F : Type*} [Field k] [Field F] [Algebra k F] {n : ℕ}
    (P : Polynomial (MvPolynomial (Fin (n + 1)) k))
    (c : Fin n → Fˣ) (a b : Fin n → F) (z : Fin 2 → F) :
    MvPolynomial.eval z (scaledLinePlanePolynomial P c a b) =
      P.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F)
        (scaledLineCoordinates c a b (z 0))) (z 1) := by
  let Λ := genericLinePolynomialCoordinates
    (fun i j => scaledParameterVector (c, a, b) (i, j))
  have hcoeff :
      ((Polynomial.aeval (z 0) : F[X] →ₐ[F] F).restrictScalars k).comp
          (MvPolynomial.aeval Λ) =
        MvPolynomial.aeval (scaledLineCoordinates c a b (z 0)) := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Λ, genericLinePolynomialCoordinates, scaledLineCoordinates]
    · simp [Λ, genericLinePolynomialCoordinates, scaledParameterVector, scaledLineCoordinates,
        div_mul_eq_mul_div, add_div]
  have hcoeff' :
      (Polynomial.evalRingHom (z 0)).comp (MvPolynomial.aeval Λ).toRingHom =
        MvPolynomial.eval₂Hom (algebraMap k F) (scaledLineCoordinates c a b (z 0)) :=
    congrArg AlgHom.toRingHom hcoeff
  rw [scaledLinePlanePolynomial, Bivariate.eval_equivMvPolynomial,
    ← Polynomial.eval₂_evalRingHom, Polynomial.eval₂_map]
  change P.eval₂ ((Polynomial.evalRingHom (z 0)).comp
    (MvPolynomial.aeval Λ).toRingHom) (z 1) = _
  rw [hcoeff']

/-- A cardinality-preserving identification of the actual line fiber with the
zero set of the literal plane polynomial. -/
def scaledLineFiber_equiv_planeZeros
    {k F : Type*} [Field k] [Field F] [Algebra k F] {n : ℕ}
    (P : Polynomial (MvPolynomial (Fin (n + 1)) k))
    (c : Fin n → Fˣ) (a b : Fin n → F) :
    {z : F × F //
      P.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F)
        (scaledLineCoordinates c a b z.1)) z.2 = 0} ≃
    {z : Fin 2 → F // MvPolynomial.eval z (scaledLinePlanePolynomial P c a b) = 0} where
  toFun z := ⟨![z.1.1, z.1.2], by
    rw [eval_scaledLinePlanePolynomial]
    simpa using z.2⟩
  invFun z := ⟨(z.1 0, z.1 1), by
    rw [← eval_scaledLinePlanePolynomial]
    exact z.2⟩
  left_inv z := Subtype.ext rfl
  right_inv z := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl

/-- A degree-only constant for the actual good line-fiber error, over every finite
target field. This is the curve estimate in the exact incidence-counting interface. -/
theorem exists_scaledLineFiber_error_of_absolutelyIrreducible (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (k F : Type u) [Field k] [Field F] [Fintype F] [Algebra k F]
        (n : ℕ) (P : Polynomial (MvPolynomial (Fin (n + 1)) k))
        (c : Fin n → Fˣ) (a b : Fin n → F),
        (scaledLinePlanePolynomial P c a b).totalDegree ≤ d →
        Irreducible ((scaledLinePlanePolynomial P c a b).map
          (algebraMap F (AlgebraicClosure F))) →
        |(Nat.card {z : F × F //
            P.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F)
              (scaledLineCoordinates c a b z.1)) z.2 = 0} : ℝ) - Nat.card F| ≤
          C * Real.sqrt (Nat.card F) := by
  obtain ⟨C, hC, hbound⟩ :=
    MvPolynomial.exists_abs_card_zeroSet_sub_card_le_sqrt_of_absolutelyIrreducible d
  refine ⟨C, hC, fun k F _ _ _ _ n P c a b hdeg hirr => ?_⟩
  have hcard :
      Nat.card {z : F × F //
        P.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F)
          (scaledLineCoordinates c a b z.1)) z.2 = 0} =
      {z : Fin 2 → F | MvPolynomial.eval z (scaledLinePlanePolynomial P c a b) = 0}.ncard := by
    rw [Nat.card_congr (scaledLineFiber_equiv_planeZeros P c a b),
      Nat.card_eq_fintype_card]
    exact Set.fintypeCard_eq_ncard
      {z : Fin 2 → F | MvPolynomial.eval z (scaledLinePlanePolynomial P c a b) = 0}
  rw [hcard, Nat.card_eq_fintype_card]
  exact hbound F (scaledLinePlanePolynomial P c a b) hdeg hirr

end
end ProfiniteDomain.PointBounds
