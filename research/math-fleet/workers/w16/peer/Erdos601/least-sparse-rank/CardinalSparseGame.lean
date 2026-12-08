import SparseNaturalRank
import MinimalSparseGame

namespace DegreePruning

open Cardinal Set
open scoped Cardinal

private theorem wins_generic {V : Type} (κ : Cardinal) (N : V → Set V)
    (n : ℕ) (v : V) :
    SparseGame.wins N (fun B : Set V => #B < κ) n v ↔ wins κ N n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp only [SparseGame.wins, wins, ih]

/-- On every neighborhood system, if each vertex has a losing horizon, there is
a pointwise least sparse rank, and it is the last horizon each vertex wins. -/
theorem exists_pointwise_least_sparse_rank {V : Type} (κ : Cardinal) (N : V → Set V)
    (loss : ∀ v, ∃ n, ¬ wins κ N n v) :
    ∃ f : V → ℕ, SparseUpward κ N f ∧
      (∀ v, wins κ N (f v) v ∧ ¬ wins κ N (f v + 1) v) ∧
      ∀ g, SparseUpward κ N g → ∀ v, f v ≤ g v := by
  have down {A B : Set V} (inc : ∀ w, A w → B w) (small : #B < κ) : #A < κ :=
    (Cardinal.mk_le_mk_of_subset (fun w hw => inc w hw)).trans_lt small
  have generic (v : V) : ∃ n, ¬ SparseGame.wins N (fun B : Set V => #B < κ) n v := by
    obtain ⟨n,fail⟩ := loss v
    exact ⟨n,fun win => fail ((wins_generic κ N n v).mp win)⟩
  obtain ⟨f,sparse,full,least⟩ := SparseGame.least_sparse_rank down generic
  exact ⟨f,sparse,fun v => ⟨(wins_generic κ N (f v) v).mp (full v).1,
    fun extra => (full v).2 ((wins_generic κ N _ v).mpr extra)⟩,least⟩

end DegreePruning

#print axioms DegreePruning.exists_pointwise_least_sparse_rank
