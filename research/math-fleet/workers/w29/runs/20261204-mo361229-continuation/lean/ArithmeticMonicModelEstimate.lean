namespace ProfiniteDomain.PointBounds

open Polynomial NumberField ProfiniteDomain.GenericLine
open scoped Classical

/-- Evaluating polynomial coordinates after coefficient reduction agrees with
evaluation in the coefficient tower, even when reduction changes characteristic. -/
theorem aeval_comp_scalar_map {O F T σ : Type*} [CommRing O] [Field F] [CommRing T]
    [Algebra O F] [Algebra F T] [Algebra O T] [IsScalarTower O F T] (v : σ → T) :
    ((MvPolynomial.aeval v : MvPolynomial σ F →ₐ[F] T).toRingHom.comp
      (MvPolynomial.map (algebraMap O F))) =
      (MvPolynomial.aeval v : MvPolynomial σ O →ₐ[O] T).toRingHom := by
  apply RingHom.ext
  intro x
  change MvPolynomial.aeval v (MvPolynomial.map (algebraMap O F) x) = MvPolynomial.aeval v x
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, ← IsScalarTower.algebraMap_eq O F T]

/-- A monic model over a domain admitting integer control of specialization has uniform square-root point error. -/
theorem monic_model_sqrt_bound_of_specialization
    (O : Type) [CommRing O] [IsDomain O] {n : ℕ}
    (keep : ∀ (B : MvPolynomial (Fin n × Fin 3) O), B ≠ 0 → ∃ z : ℤ, z ≠ 0 ∧
      ∀ (F : Type) [Field F] (φ : O →+* F), (z : F) ≠ 0 → B.map φ ≠ 0)
    (P : Polynomial (MvPolynomial (Fin (n+1)) O)) (hP : P.Monic)
    (E : Type) [Field E] [Algebra O E]
    [Algebra (MvPolynomial (Fin n × Fin 3) O) E]
    [IsScalarTower O (MvPolynomial (Fin n × Fin 3) O) E]
    [IsFractionRing (MvPolynomial (Fin n × Fin 3) O) E]
    (habs : Irreducible ((Bivariate.equivMvPolynomial E
      (P.map (MvPolynomial.aeval (genericLinePolynomialCoordinates
        (fun i j => algebraMap (MvPolynomial (Fin n × Fin 3) O) E
          (MvPolynomial.X (i,j))))).toRingHom)).map (algebraMap E (AlgebraicClosure E)))) :
    ∃ z : ℤ, z ≠ 0 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (F : Type) [Field F] [Fintype F] [Algebra O F], (z : F) ≠ 0 →
      let P' := P.map (MvPolynomial.map (algebraMap O F))
      |(Nat.card ((Polynomial (MvPolynomial (Fin (n+1)) F) ⧸ Ideal.span {P'}) →ₐ[F] F) : ℝ) /
        (Nat.card F : ℝ)^(n+1) - 1| ≤ C * (Nat.card F : ℝ)^(-(1/2 : ℝ)) := by
  classical
  let D := MvPolynomial (Fin n × Fin 3) O
  let Xp (i : Fin n) (j : Fin 3) : D := MvPolynomial.X (i,j)
  obtain ⟨B, hB, d, hs⟩ := exists_away_genericLine_absolutelyIrreducible (E := E) Xp
    (fun i => MvPolynomial.X_ne_zero (i,0)) P habs
  obtain ⟨z, hz, hred⟩ := keep B hB
  let H : ℝ := (P.natDegree + 1 : ℕ) * (∑ _i : Fin n × Fin 3, (B.totalDegree : ℝ))
  have hH : 0 ≤ H := by dsimp [H]; positivity
  obtain ⟨C, hC, hcount⟩ := uniform_monic_incidence_sqrt_error d H hH
  refine ⟨z, hz, C, hC, ?_⟩
  intro F _ _ _ hzF
  let φ := algebraMap O F
  let P' := P.map (MvPolynomial.map φ)
  let B' := B.map φ
  apply hcount F n P' (hP.map _) B' (hred F φ hzF)
  · apply mul_le_mul _ _ (Finset.sum_nonneg fun i _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact_mod_cast Nat.add_le_add_right (Polynomial.natDegree_map_le (p := P) (f := MvPolynomial.map φ)) 1
    · apply Finset.sum_le_sum
      intro i _
      exact_mod_cast (B'.degreeOf_le_totalDegree i).trans (totalDegree_map_le φ B)
  · intro c a b hgood
    let v := scaledParameterVector (c,a,b)
    let ev : D →ₐ[O] F := MvPolynomial.aeval v
    have heval (i : Fin n) (j : Fin 3) : ev (Xp i j) = v (i,j) := MvPolynomial.aeval_X v (i,j)
    have hden (i : Fin n) : ev (Xp i 0) ≠ 0 := by
      rw [heval]
      simpa [v, scaledParameterVector] using (c i).ne_zero
    have hnonzero : ev B ≠ 0 := by
      change MvPolynomial.eval₂ (algebraMap O F) v B ≠ 0
      simpa [v, B', φ, MvPolynomial.eval₂_map] using hgood
    have h := hs F ev hnonzero hden
    simp only [heval] at h
    let coords := genericLinePolynomialCoordinates (fun i j => v (i,j))
    have eqn : scaledLinePlanePolynomial P' c a b =
        Bivariate.equivMvPolynomial F (P.map (MvPolynomial.aeval coords).toRingHom) := by
      change Bivariate.equivMvPolynomial F ((P.map (MvPolynomial.map φ)).map
        (MvPolynomial.aeval coords).toRingHom) = _
      rw [Polynomial.map_map, aeval_comp_scalar_map (O := O) (F := F)]
    rw [eqn]
    exact h

/-- Quantitative point estimate for an integral model over a number ring. -/
theorem number_field_monic_model_sqrt_bound
    (K : Type) [Field K] [NumberField K] {n : ℕ}
    (P : Polynomial (MvPolynomial (Fin (n+1)) (RingOfIntegers K))) (hP : P.Monic)
    (E : Type) [Field E] [Algebra (RingOfIntegers K) E]
    [Algebra (MvPolynomial (Fin n × Fin 3) (RingOfIntegers K)) E]
    [IsScalarTower (RingOfIntegers K) (MvPolynomial (Fin n × Fin 3) (RingOfIntegers K)) E]
    [IsFractionRing (MvPolynomial (Fin n × Fin 3) (RingOfIntegers K)) E]
    (habs : Irreducible ((Bivariate.equivMvPolynomial E
      (P.map (MvPolynomial.aeval (genericLinePolynomialCoordinates
        (fun i j => algebraMap (MvPolynomial (Fin n × Fin 3) (RingOfIntegers K)) E
          (MvPolynomial.X (i,j))))).toRingHom)).map (algebraMap E (AlgebraicClosure E)))) :
    ∃ z : ℤ, z ≠ 0 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (F : Type) [Field F] [Fintype F] [Algebra (RingOfIntegers K) F], (z : F) ≠ 0 →
      let P' := P.map (MvPolynomial.map (algebraMap (RingOfIntegers K) F))
      |(Nat.card ((Polynomial (MvPolynomial (Fin (n+1)) F) ⧸ Ideal.span {P'}) →ₐ[F] F) : ℝ) /
        (Nat.card F : ℝ)^(n+1) - 1| ≤ C * (Nat.card F : ℝ)^(-(1/2 : ℝ)) := by
  exact monic_model_sqrt_bound_of_specialization (RingOfIntegers K)
    (fun B hB => ArithmeticSpecialization.exists_integer_preserving_polynomial_nonzero K B hB) P hP E habs

/-- Quantitative point estimate after choosing a principal open of the number ring for coefficients. -/
theorem localized_number_field_monic_sqrt_bound
    (K : Type) [Field K] [NumberField K] (s : RingOfIntegers K) (hs : s ≠ 0) {n : ℕ}
    (P : Polynomial (MvPolynomial (Fin (n+1)) (Localization.Away s))) (hP : P.Monic)
    (E : Type) [Field E] [Algebra (Localization.Away s) E]
    [Algebra (MvPolynomial (Fin n × Fin 3) (Localization.Away s)) E]
    [IsScalarTower (Localization.Away s) (MvPolynomial (Fin n × Fin 3) (Localization.Away s)) E]
    [IsFractionRing (MvPolynomial (Fin n × Fin 3) (Localization.Away s)) E]
    (habs : Irreducible ((Bivariate.equivMvPolynomial E
      (P.map (MvPolynomial.aeval (genericLinePolynomialCoordinates
        (fun i j => algebraMap (MvPolynomial (Fin n × Fin 3) (Localization.Away s)) E
          (MvPolynomial.X (i,j))))).toRingHom)).map (algebraMap E (AlgebraicClosure E)))) :
    ∃ z : ℤ, z ≠ 0 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (F : Type) [Field F] [Fintype F] [Algebra (Localization.Away s) F], (z : F) ≠ 0 →
      let P' := P.map (MvPolynomial.map (algebraMap (Localization.Away s) F))
      |(Nat.card ((Polynomial (MvPolynomial (Fin (n+1)) F) ⧸ Ideal.span {P'}) →ₐ[F] F) : ℝ) /
        (Nat.card F : ℝ)^(n+1) - 1| ≤ C * (Nat.card F : ℝ)^(-(1/2 : ℝ)) := by
  letI : IsDomain (Localization.Away s) := IsLocalization.Away.isDomain _ hs
  exact monic_model_sqrt_bound_of_specialization (Localization.Away s)
    (fun B hB => ArithmeticSpecialization.preserve_nonzero_localized_polynomial K s B hB) P hP E habs

end ProfiniteDomain.PointBounds
