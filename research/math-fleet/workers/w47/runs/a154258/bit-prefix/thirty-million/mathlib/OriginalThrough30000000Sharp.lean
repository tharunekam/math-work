module
public import UniformBudget
public import Range196444To30000000

public section
namespace A154258.SegmentedPrimeCover
theorem uniform_30000000 (cap : Nat) : UniformBudget cap 30000000 ↔ 196443 ≤ cap :=
  uniform_budget_from_range (by decide) range_196444_30000000 cap
theorem represent_30000000 : ∀ n : Nat, 5 ≤ n → n ≤ 30000000 → ∃ p s t : Nat, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t^2 = n := by
  intro n lo hi
  have h := ((uniform_30000000 196443).mpr (Nat.le_refl _) : UniformBudget 196443 30000000)
  obtain ⟨p,s,t,pr,odd,hs,ht,par,_,eq⟩ := h n lo hi
  exact ⟨p,s,t,pr,odd,hs,ht,par,eq⟩
#print axioms uniform_30000000
#print axioms represent_30000000
end A154258.SegmentedPrimeCover
