import Mathlib

namespace W68RegularOrder

/-- An order supporting a finite regular graph with no four-cycle as a subgraph. -/
def HasOrder (k n : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin n),
    (∀ [DecidableRel G.Adj] (v : Fin n), G.degree v = k) ∧
      ¬ (SimpleGraph.cycleGraph 4).IsContained G

theorem hasOrder_zero (k : ℕ) : HasOrder k 0 := by
  refine ⟨⊥, ?_, ?_⟩
  · intro _ v
    exact Fin.elim0 v
  · rintro ⟨f⟩
    exact Fin.elim0 (f (0 : Fin 4))

end W68RegularOrder
