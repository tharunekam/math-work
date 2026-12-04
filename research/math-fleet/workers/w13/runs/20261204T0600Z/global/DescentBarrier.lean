module

public import Mathlib.NumberTheory.Divisors

/-! Exact countermodels to possible scaling-descent arguments for Erdős 647.
These are auxiliary facts; they do not prove or refute the full problem. -/

@[expose] public section

namespace Erdos647Global

def Budget (n : ℕ) : Prop :=
  ∀ m : Fin n, (m : ℕ) + (m : ℕ).divisors.card ≤ n + 2

def EvenBudget (n : ℕ) : Prop :=
  ∀ m : Fin n, 2 ∣ (m : ℕ) → (m : ℕ) + (m : ℕ).divisors.card ≤ n + 2

theorem obstruction_does_not_scale :
    (56 : ℕ).divisors.card > 4 + 2 ∧
    (2 * 56 : ℕ).divisors.card ≤ 2 * 4 + 2 := by decide

theorem all_even_budgets_can_hold_without_half_scale_budget :
    EvenBudget 120 ∧ ¬ Budget 60 := by
  unfold EvenBudget Budget
  decide

theorem exact_failures_at_sixty (m : Fin 60) :
    (60 + 2 < (m : ℕ) + (m : ℕ).divisors.card) ↔ (m : ℕ) = 56 := by
  revert m
  decide

theorem exact_failures_at_one_twenty (m : Fin 120) :
    (120 + 2 < (m : ℕ) + (m : ℕ).divisors.card) ↔
      (m : ℕ) = 117 ∨ (m : ℕ) = 119 := by
  revert m
  decide

end Erdos647Global

#print axioms Erdos647Global.obstruction_does_not_scale
#print axioms Erdos647Global.all_even_budgets_can_hold_without_half_scale_budget
#print axioms Erdos647Global.exact_failures_at_sixty
#print axioms Erdos647Global.exact_failures_at_one_twenty
