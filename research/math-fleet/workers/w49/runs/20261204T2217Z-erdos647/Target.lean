import FormalConjectures.ErdosProblems.«647»

/- Research skeleton only. This file is not a submission. -/
namespace W49
open ArithmeticFunction.sigma

abbrev Root : Prop := type_of% @Erdos647.erdos_647

/-- A pointwise witness can be checked against the original indexed supremum. -/
theorem from_pointwise (n : ℕ) (hn : 24 < n)
    (h : ∀ m : Fin n, (m : ℕ) + σ 0 (m : ℕ) ≤ n + 2) : Root := by
  exact ⟨n, hn, ciSup_le h⟩

/-- Outstanding exact root. -/
theorem root : Root := by
  sorry
end W49
