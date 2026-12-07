module
prelude
public import RamseyCostCauchy
public import Init.Classical

public section

namespace Erdos77RankCost

open Erdos77Universality

/-- Select the real minimum over all field models for each graph in any
sequence of k-clique avoiders. Its normalized Cauchy behavior agrees
exactly with that of the dyadic log order of the same graph sequence. -/
theorem exists_optimal_avoider_cost (K : Type) [Lean.Grind.Field K] {V : Nat → Type}
    (R : (k : Nat) → V k → V k → Bool)
    (sym : ∀ k x y,R k x y=R k y x) (S : (k : Nat) → List (V k))
    (avoid : ∀ k,0<k → ∀ c T,Mono (R k) c (S k) T → T.length<k) :
    ∃ cost : Nat → Nat, (∀ k,0<k → Feasible K (R k) (S k) (cost k) ∧
      ∀ q, Feasible K (R k) (S k) q → cost k≤q) ∧
      (RatioCauchy cost ↔ RatioCauchy (fun k => height (S k).length)) := by
  have pick (k : Nat) : ∃ q, 0<k → Feasible K (R k) (S k) q ∧
      (∀ z, Feasible K (R k) (S k) z → q≤z) ∧
      q≤height (S k).length ∧ height (S k).length≤q+height k := by
    by_cases hk : 0<k
    · obtain ⟨q,h⟩ := minimum_cost_window K (R k) (sym k) (S k) k hk (avoid k hk)
      exact ⟨q,fun _ => h⟩
    · exact ⟨0,fun pos => False.elim (hk pos)⟩
  let cost (k : Nat) := Classical.choose (pick k)
  refine ⟨cost,?_,cost_cauchy_iff ?_⟩
  · intro k hk
    have h := Classical.choose_spec (pick k) hk
    exact ⟨h.1,h.2.1⟩
  · intro k hk
    exact (Classical.choose_spec (pick k) hk).2.2

end Erdos77RankCost

#print axioms Erdos77RankCost.exists_optimal_avoider_cost
