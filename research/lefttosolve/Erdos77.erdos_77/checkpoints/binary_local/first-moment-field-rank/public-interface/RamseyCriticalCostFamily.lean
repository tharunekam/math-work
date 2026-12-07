module
public import RamseyCliqueListBridge
public import RamseyBounds
public import RamseyCostFamily
public import RamseyHeightShift

public section

namespace Erdos77RankCost

noncomputable def edgeBit {V : Type} (G : SimpleGraph V) (x y : V) : Bool :=
  @decide (G.Adj x y) (Classical.propDecidable _)

/-- At the actual canonical critical orders, every sequence of avoiding
graphs has optimal dyadic field-edit budgets with exactly the same
normalized Cauchy behavior as the binary heights of R(k,k)-1. -/
theorem critical_budget_cauchy (K : Type) [Lean.Grind.Field K]
    (G : (k : ℕ) → SimpleGraph (Fin (SimpleGraph.diagonalRamsey k-1)))
    (avoids : ∀ k,0<k → (G k).CliqueFree k ∧ (G k)ᶜ.CliqueFree k) :
    ∃ cost : ℕ → ℕ, (∀ k,0<k →
      Feasible K (edgeBit (G k)) Finset.univ.toList (cost k) ∧
        ∀ q, Feasible K (edgeBit (G k)) Finset.univ.toList q → cost k≤q) ∧
      (RatioCauchy cost ↔ RatioCauchy (fun k => height (SimpleGraph.diagonalRamsey k))) := by
  classical
  let S (k : ℕ) := (Finset.univ : Finset (Fin (SimpleGraph.diagonalRamsey k-1))).toList
  have sym (k : ℕ) (x y : Fin (SimpleGraph.diagonalRamsey k-1)) :
      edgeBit (G k) x y=edgeBit (G k) y x := decide_eq_decide.mpr ((G k).adj_comm x y)
  have free (k : ℕ) (hk : 0<k) : ∀ c T,Erdos77Universality.Mono
      (edgeBit (G k)) c (S k) T → T.length<k := by
    exact Erdos77CriticalFieldRank.cliqueFree_avoids_lists (G k) (avoids k hk).1 (avoids k hk).2 (S k)
  obtain ⟨cost,least,eq⟩ := exists_optimal_avoider_cost K (fun k => edgeBit (G k)) sym S free
  refine ⟨cost,least,?_⟩
  have critical : RatioCauchy cost ↔ RatioCauchy (fun k => height (SimpleGraph.diagonalRamsey k-1)) := by
    simpa only [S,Finset.length_toList,Finset.card_univ,Fintype.card_fin] using eq
  apply critical.trans
  apply (height_succ_cauchy (fun k => SimpleGraph.diagonalRamsey k-1)).trans
  apply ratio_cauchy_congr 1
  intro k hk
  have pos := Erdos77Bounds.le_diagonalRamsey k
  rw [show SimpleGraph.diagonalRamsey k-1+1=SimpleGraph.diagonalRamsey k by omega]

end Erdos77RankCost

#print axioms Erdos77RankCost.critical_budget_cauchy
