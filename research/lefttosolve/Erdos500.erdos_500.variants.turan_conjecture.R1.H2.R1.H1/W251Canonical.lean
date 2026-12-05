import W251Certificate
import W251NormalForm
import W251FlagScores

/-! # The restricted tetrahedron inequality -/

namespace W251Canonical

open Filter

theorem certificate_nonnegative : W251Density.CertificateNonnegative :=
  certificate_of_tables (fun _ => W251NormalForm.mem_representatives)
    (fun _ => W251Flags.representative_score_nonneg)

/-- The restricted tetrahedron upper bound in the registered finite-hypergraph formulation. -/
theorem restricted_tetrahedron :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, ∀ G : Finset (Finset (Fin n)),
      G ⊆ Finset.univ.powersetCard 3 → ¬ G.ContainsCompleteHypergraph 3 4 →
      (∀ S : Finset (Fin n), S.card = 4 → (G.hypergraphInduce S).card ≠ 1) →
        (G.card : ℝ) ≤ (5 / 9 + ε) * (n.choose 3 : ℝ) :=
  W251Density.upper_of_certificate certificate_nonnegative

end W251Canonical
