import Mathlib

namespace Erdos132.TwoFiberBudget

theorem small_fiber (s : ℕ) (h : s≤3) : s*(s-1)≤2*s := by
  interval_cases s <;> decide

theorem total_budget (b c : ℕ) (hb : b≤9) (hc : c≤9) :
    b*(b-1)+c*(c-1)<8*(b+c+1) := by
  interval_cases b <;> interval_cases c <;> decide

theorem high_budget_pairs (b c : ℕ) (hb : 4≤b ∧ b≤9)
    (hc : b≤c ∧ c≤9) (hn : 11≤b+c)
    (hm : 6*(b+c+1)≤b*(b-1)+c*(c-1)) :
    (b,c) ∈ ([(4,9),(5,9),(6,9),(7,8),(7,9),(8,8),(8,9),(9,9)] :
      List (ℕ × ℕ)) := by
  obtain ⟨hbl, hbu⟩ := hb
  obtain ⟨hbc, hcu⟩ := hc
  have finite : ∀ x y : Fin 10,
      4 ≤ x.val → x.val ≤ y.val → 11 ≤ x.val + y.val →
      6 * (x.val + y.val + 1) ≤
        x.val * (x.val - 1) + y.val * (y.val - 1) →
      (x.val, y.val) ∈ ([(4,9),(5,9),(6,9),(7,8),(7,9),(8,8),(8,9),(9,9)] :
        List (ℕ × ℕ)) := by decide
  exact finite ⟨b, by omega⟩ ⟨c, by omega⟩ hbl hbc hn hm

end Erdos132.TwoFiberBudget

#print axioms Erdos132.TwoFiberBudget.small_fiber
#print axioms Erdos132.TwoFiberBudget.total_budget
#print axioms Erdos132.TwoFiberBudget.high_budget_pairs
