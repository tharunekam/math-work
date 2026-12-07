module
public import RamseyCriticalCostFamily
public import RamseyRootMetric

public section

namespace Erdos77RankCost

open Filter

/-- Critical graphs exist at every positive parameter, so the sequence
of critical Ramsey orders used by the rank-error reduction is inhabited. -/
theorem exists_critical_avoider_sequence : ∃ G : (k : ℕ) →
    SimpleGraph (Fin (SimpleGraph.diagonalRamsey k-1)),
    ∀ k,0<k → (G k).CliqueFree k ∧ (G k)ᶜ.CliqueFree k := by
  classical
  let G (k : ℕ) : SimpleGraph (Fin (SimpleGraph.diagonalRamsey k-1)) :=
    if h : 0<k then Classical.choose (Erdos77Bounds.exists_critical_graph h) else ⊥
  refine ⟨G,?_⟩
  intro k hk
  simp only [G,dif_pos hk]
  exact Classical.choose_spec (Erdos77Bounds.exists_critical_graph hk)

/-- For every field and every chosen sequence of critical graphs, the
actual diagonal Ramsey roots have a limit if and only if the normalized
minimum rank-plus-edit budgets satisfy the integer Cauchy test. -/
theorem critical_cost_iff_ramsey_roots (K : Type) [Lean.Grind.Field K]
    (G : (k : ℕ) → SimpleGraph (Fin (SimpleGraph.diagonalRamsey k-1)))
    (avoids : ∀ k,0<k → (G k).CliqueFree k ∧ (G k)ᶜ.CliqueFree k) :
    ∃ cost : ℕ→ℕ, (∀ k,0<k →
      Feasible K (edgeBit (G k)) Finset.univ.toList (cost k) ∧
        ∀ q, Feasible K (edgeBit (G k)) Finset.univ.toList q → cost k≤q) ∧
      (RatioCauchy cost ↔ ∃ L : ℝ,
        Tendsto (fun k : ℕ => (SimpleGraph.diagonalRamsey k:ℝ)^(1/(k:ℝ))) atTop (nhds L)) := by
  obtain ⟨cost,minimal,eq⟩ := critical_budget_cauchy K G avoids
  refine ⟨cost,minimal,eq.trans (height_cauchy_iff_root_converges _ ?_)⟩
  intro k pos
  exact Nat.lt_of_lt_of_le pos (Erdos77Bounds.le_diagonalRamsey k)

end Erdos77RankCost

#print axioms Erdos77RankCost.exists_critical_avoider_sequence
#print axioms Erdos77RankCost.critical_cost_iff_ramsey_roots
