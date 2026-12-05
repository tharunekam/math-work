import W390Quartets
import W390AnchorBlocks

namespace W390Approximation

/-- A label bound and violation threshold uniform in the size of the input. -/
def BoundedApproximation : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ n, N ≤ n → ∀ G : Finset (Finset (Fin n)),
      G ⊆ Finset.univ.powersetCard 3 → ¬ G.ContainsCompleteHypergraph 3 4 →
      ((W390.singleFour G).card : ℝ) ≤ δ * (n.choose 4 : ℝ) →
      ∃ c : Fin n → Fin K, ∃ table : Fin K → Fin K → Fin K → Bool,
        (W390AnchorBlocks.tripleError (W390Quartets.color G)
          (fun a b d => table (c a) (c b) (c d)) : ℝ) ≤ ε * (n : ℝ)^3

/-- Encoding a finite set of labels by integers preserves all predictions. -/
theorem reindex {V I : Type*} [Fintype V] [Fintype I]
    (c : V → I) (T : I → I → I → Bool) (signal : V → V → V → Bool) :
    ∃ f : V → Fin (Fintype.card I), ∃ U : Fin (Fintype.card I) →
      Fin (Fintype.card I) → Fin (Fintype.card I) → Bool,
      W390AnchorBlocks.tripleError signal (fun a b d => U (f a) (f b) (f d)) =
        W390AnchorBlocks.tripleError signal (fun a b d => T (c a) (c b) (c d)) := by
  classical
  let e := Fintype.equivFin I
  refine ⟨fun x => e (c x), fun i j k => T (e.symm i) (e.symm j) (e.symm k), ?_⟩
  simp

end W390Approximation
