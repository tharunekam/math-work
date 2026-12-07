import TerminalFixedPoints

/-!
The bounded iteration in the A247824 counterexample also identifies the first
positive index at which the strict prime rank falls below that index.
-/

namespace W854.ExactTerminal

def argument (k a : ℕ) : ℕ := k * (a + 1322164) - 20868473

theorem least_postfixed {k t z : ℕ} (lower : t ≤ (step k)^[850] 1)
    (positive : 1 ≤ z) (post : step k z ≤ z) : t ≤ z := by
  have fixed : step k z = z := le_antisymm post (le_max_left _ _)
  exact lower.trans (at_most_fixed positive fixed 850)

theorem first_rank_crossing {k t : ℕ} (positive : 1 ≤ t)
    (lower : t ≤ (step k)^[850] 1) (terminal : Nat.primeCounting' (argument k t) < t) :
    IsLeast {z : ℕ | 1 ≤ z ∧ Nat.primeCounting' (argument k z) < z} t := by
  refine ⟨⟨positive, terminal⟩, ?_⟩
  intro z hz
  obtain ⟨one_le, rank_lt⟩ := hz
  apply least_postfixed lower one_le
  apply max_le le_rfl
  exact (min_le_right _ _).trans (Nat.succ_le_of_lt rank_lt)

end W854.ExactTerminal

#print axioms W854.ExactTerminal.least_postfixed
#print axioms W854.ExactTerminal.first_rank_crossing
