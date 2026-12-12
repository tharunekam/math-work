import Mathlib
namespace W32BilateralValuations

theorem low_sum_strict (a b e : ℕ) (h : a+b<e) : a+e>b ∧ b+e>a := by omega

theorem same_orientation_not_low (a b e l : ℕ) (h : e+2*min a b ≤ l) : ¬ l<e := by omega

theorem unresolved_cost (a b e : ℕ) (h : e ≤ a+b) : e-a ≤ b := by omega

theorem opposite_low_recovers (a b e l : ℕ) (h : l=a+b) (hl : l<e) : l-a=b ∧ a+b<e := by omega

end W32BilateralValuations
