namespace ProfiniteDomain.PointBounds

open scoped Classical

/-- The actual hypersurface count is uniformly within epsilon once the finite field is large. -/
theorem exists_monic_hypersurface_relative_error_threshold
    {k : Type*} [Field k] {n : ℕ}
    (P : Polynomial (MvPolynomial (Fin (n + 1)) k)) (hP : P.Monic)
    (B : MvPolynomial (Fin n × Fin 3) k) (hB : B ≠ 0)
    (C : ℝ) (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ (F : Type*) [Field F] [Fintype F] [Algebra k F],
      M ≤ Nat.card F →
      (∀ (c : Fin n → Fˣ) (a b : Fin n → F),
        MvPolynomial.eval₂ (algebraMap k F) (scaledParameterVector (c, a, b)) B ≠ 0 →
        |(Nat.card {z : F × F //
            P.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F)
              (scaledLineCoordinates c a b z.1)) z.2 = 0} : ℝ) - Nat.card F| ≤
          C * Real.sqrt (Nat.card F)) →
      |(Nat.card {z : (Fin (n + 1) → F) × F //
          P.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F) z.1) z.2 = 0} : ℝ) /
            (Nat.card F : ℝ) ^ (n + 1) - 1| ≤ ε := by
  obtain ⟨M, hM⟩ := exists_nat_threshold_sqrt_error C
    ((P.natDegree + 1 : ℕ) * (∑ i, (B.degreeOf i : ℝ))) hC (by positivity) hε
  refine ⟨M, ?_⟩
  intro F _ _ _ hcard hgood
  exact (monic_hypersurface_relative_error_of_scaled_lines P hP B hB C hC hgood).trans
    (hM (Nat.card F) hcard)

end ProfiniteDomain.PointBounds
