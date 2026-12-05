import W390Bounded
import W390RemovalProof

namespace W390Canonical

open Filter

/-- Simultaneous induced removal for tetrahedra and four-sets with one edge.
The edit distance counts both deleted and inserted triples. -/
theorem simultaneous_induced_removal :
    ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ G : Finset (Finset (Fin n)), G ⊆ Finset.univ.powersetCard 3 →
      ¬ G.ContainsCompleteHypergraph 3 4 →
      ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
        (fun S => (G.hypergraphInduce S).card = 1)).card : ℝ) ≤ δ * (n.choose 4 : ℝ) →
      ∃ H : Finset (Finset (Fin n)), H ⊆ Finset.univ.powersetCard 3 ∧
        ¬ H.ContainsCompleteHypergraph 3 4 ∧
        (∀ S : Finset (Fin n), S.card = 4 → (H.hypergraphInduce S).card ≠ 1) ∧
        (((G \ H).card : ℝ) + ((H \ G).card : ℝ)) ≤ η * (n.choose 3 : ℝ) :=
  W390RemovalProof.removal_of_boundedApproximation W390Approximation.bounded_approximation

end W390Canonical
