module
public import ProfileExtrema
public import OriginalThrough30000000Sharp
import ProfileJoin4004001To10364107
import ProfileJoin10364108To17582215

public section
namespace A154258.SegmentedPrimeCover

private theorem relax {a b n : Nat} (le : a ≤ b) (repr : OriginalBounded a n) : OriginalBounded b n := by
  obtain ⟨p,s,t,pr,odd,hs,ht,par,budget,eq⟩ := repr
  exact ⟨p,s,t,pr,odd,hs,ht,par,Nat.le_trans budget le,eq⟩

private theorem extend_prefix {a old hi : Nat} (h : UniformBudget a old)
    (tail : CoreRange a (old+1) hi) : UniformBudget a hi := by
  intro n lo bound
  by_cases earlier : n ≤ old
  · exact h n lo earlier
  · exact original_of_core (tail n (by omega) bound)

private theorem first_prefix : UniformBudget 121397 10364107 :=
  extend_prefix ((exact_four_million_budget _).mpr (Nat.le_refl _)) profile_join_4004001_10364107

private theorem second_prefix : UniformBudget 188497 17582215 := by
  apply extend_prefix (old := 10364107) _ profile_join_10364108_17582215
  intro n lo hi
  exact relax (by decide : 121397 ≤ 188497) (first_prefix n lo hi)

theorem first_budget_plateau {hi cap : Nat} (lo : 3527890 ≤ hi) (last : hi ≤ 10364107) :
    UniformBudget cap hi ↔ 121397 ≤ cap := by
  constructor
  · intro h
    obtain ⟨p,s,t,pr,_,hs,ht,_,bd,eq⟩ := h 3527890 (by decide) lo
    exact Nat.le_trans (short_least_original pr hs ht eq) bd
  · intro h n a b
    exact relax h (first_prefix n a (Nat.le_trans b last))

theorem middle_budget_plateau {hi cap : Nat} (lo : 10364108 ≤ hi) (last : hi ≤ 17582215) :
    UniformBudget cap hi ↔ 188497 ≤ cap := by
  constructor
  · intro h
    obtain ⟨p,s,t,pr,_,hs,ht,_,bd,eq⟩ := h 10364108 (by decide) lo
    exact Nat.le_trans (middle_least_original pr hs ht eq) bd
  · intro h n a b
    exact relax h (second_prefix n a (Nat.le_trans b last))

theorem final_budget_plateau {hi cap : Nat} (lo : 17582216 ≤ hi) (last : hi ≤ 30000000) :
    UniformBudget cap hi ↔ 196443 ≤ cap := by
  constructor
  · intro h
    exact (original_budget_17582216 cap).mp (h 17582216 (by decide) lo)
  · intro h n a b
    exact (uniform_30000000 cap).mpr h n a (Nat.le_trans b last)

#print axioms first_budget_plateau
#print axioms middle_budget_plateau
#print axioms final_budget_plateau
end A154258.SegmentedPrimeCover
