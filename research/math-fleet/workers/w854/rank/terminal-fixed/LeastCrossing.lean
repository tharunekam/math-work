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

theorem rank_crossing_iff_nth {x m : ℕ} (positive : 1 ≤ m) :
    Nat.primeCounting' x < m ↔ x ≤ Nat.nth Nat.Prime (m - 1) := by
  constructor
  · intro small
    by_contra! before
    have count := Nat.monotone_primeCounting' (show Nat.nth Nat.Prime (m - 1) + 1 ≤ x by omega)
    change Nat.count Nat.Prime (Nat.nth Nat.Prime (m - 1) + 1) ≤ Nat.primeCounting' x at count
    rw [Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime] at count
    omega
  · intro before
    have count := Nat.monotone_primeCounting' before
    rw [Nat.primeCounting'_nth_eq] at count
    omega

theorem first_nth_crossing {k t : ℕ} (positive : 1 ≤ t)
    (lower : t ≤ (step k)^[850] 1) (terminal : Nat.primeCounting' (argument k t) < t) :
    IsLeast {z : ℕ | 1 ≤ z ∧ argument k z ≤ Nat.nth Nat.Prime (z - 1)} t := by
  have least := first_rank_crossing positive lower terminal
  refine ⟨⟨positive, (rank_crossing_iff_nth positive).mp terminal⟩, ?_⟩
  intro z hz
  exact least.2 ⟨hz.1, (rank_crossing_iff_nth hz.1).mpr hz.2⟩

end W854.ExactTerminal

#print axioms W854.ExactTerminal.least_postfixed
#print axioms W854.ExactTerminal.first_rank_crossing

#print axioms W854.ExactTerminal.rank_crossing_iff_nth
#print axioms W854.ExactTerminal.first_nth_crossing
