namespace ProfiniteDomain.PointBounds

open Polynomial
open scoped nonZeroDivisors


/-- Transfer a point-count estimate for a specific primitive model to any affine
subalgebra with the same function field. No dimension formula, boundary
estimate, or identification of opens is assumed. -/
theorem affine_point_threshold_of_monic_model
    (k K : Type) [Field k] [Field K] [Algebra k K]
    (A : Subalgebra k K) [Algebra.FiniteType k A] [IsFractionRing A K]
    {d : ℕ} (t : Fin (d + 1) → K) (ht : AlgebraicIndependent k t)
    (y : K) (P : Polynomial (MvPolynomial (Fin (d + 1)) k)) (hP : P.Monic)
    (hker : ∀ f, eval₂ (MvPolynomial.aeval t).toRingHom y f = 0 ↔ P ∣ f)
    (hgen : IntermediateField.adjoin k (Set.range t ∪ {y}) = ⊤)
    (hpoints : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ (F : Type) [Field F] [Fintype F] [Algebra k F],
      M ≤ Nat.card F →
        |(Nat.card ((Polynomial (MvPolynomial (Fin (d + 1)) k) ⧸ Ideal.span {P}) →ₐ[k] F) : ℝ) /
          (Nat.card F : ℝ) ^ (d + 1) - 1| ≤ ε) :
    ringKrullDim A = (d : WithBot ℕ∞) + 1 ∧
      ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ (F : Type) [Field F] [Algebra k F] [Finite F],
        M ≤ Nat.card F →
        |(Nat.card (A →ₐ[k] F) : ℝ) / (Nat.card F : ℝ) ^ (d + 1) - 1| ≤ ε := by
  classical
  let Q := Polynomial (MvPolynomial (Fin (d + 1)) k) ⧸ Ideal.span {P}
  obtain ⟨hQ, a, b, ha, hb, ⟨e⟩⟩ :=
    Field.exists_common_principal_open_of_hypersurface_model ht hP hker hgen A
  letI : IsDomain Q := hQ
  letI : Nontrivial (AdjoinRoot P) := (inferInstance : Nontrivial Q)
  have hdimQ : ringKrullDim Q = (d : WithBot ℕ∞) + 1 := ringKrullDim_monic_model k d P hP
  have hdimA := (ringKrullDim_eq_of_common_principal_open k A Q a b ha hb e).trans hdimQ
  refine ⟨hdimA, fun ε hε => ?_⟩
  apply point_threshold_of_common_principal_open a b (mem_nonZeroDivisors_of_ne_zero ha)
    (mem_nonZeroDivisors_of_ne_zero hb) d hdimA hdimQ e (fun _ _ _ => 1) _ hε
  intro δ hδ
  obtain ⟨M, hM⟩ := hpoints δ hδ
  refine ⟨M, fun F _ _ _ hF => ?_⟩
  letI := Fintype.ofFinite F
  exact hM F hF

/-- Uniform relative point counts for the given affine algebra itself. The
hypersurface model, the common open, both dimensions, and the exceptional
locus are constructed internally. Only the existence of a transcendental
element is used to select the positive-dimensional case. -/
theorem exists_affine_point_threshold_of_transcendental
    (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K]
    [Algebra.EssFiniteType k K] [Algebra.IsGeometricallyIrreducible k K]
    (A : Subalgebra k K) [Algebra.FiniteType k A] [IsFractionRing A K]
    {z : K} (hz : Transcendental k z) :
    ∃ d : ℕ, ringKrullDim A = (d : WithBot ℕ∞) + 1 ∧
      ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ (F : Type) [Field F] [Algebra k F] [Finite F],
        M ≤ Nat.card F →
        |(Nat.card (A →ₐ[k] F) : ℝ) / (Nat.card F : ℝ) ^ (d + 1) - 1| ≤ ε := by
  classical
  obtain ⟨d, t, y, P, ht, hP, hker, _hder, hgen, hpoints⟩ :=
    exists_primitive_model_with_point_threshold k K hz
  exact ⟨d, affine_point_threshold_of_monic_model k K A t ht y P hP hker hgen hpoints⟩

end ProfiniteDomain.PointBounds
