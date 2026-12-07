module
public import RamseyAlterationThree
public import RamseyCliqueListBridge
public import RamseyCriticalEditDeficit

@[expose] public section

namespace Erdos77CriticalFieldRank

open Erdos77FactorRigidity

theorem critical_altered_width {K : Type} [Lean.Grind.Field K] {k : ℕ} (hk : 3≤k)
    (G : SimpleGraph (Fin (SimpleGraph.diagonalRamsey k-1))) [DecidableRel G.Adj]
    (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k)
    (M : Fin (SimpleGraph.diagonalRamsey k-1) → Fin (SimpleGraph.diagonalRamsey k-1) → K)
    (r : ℕ) (rank : FactorRankAtMost r M)
    (fit : ∀ x y,x≠y → M x y=if G.Adj x y then 1 else 0) : (k+1)/2-1≤r := by
  let t := (k-3)/2
  have scale : 2*t+3≤k := by dsimp only [t]; omega
  have size : k*2^t≤SimpleGraph.diagonalRamsey k-1 :=
    Nat.le_sub_one_of_lt (scaled_alteration_three t k scale)
  have width := cliqueFree_host_forces_width G k t r (by omega) red blue
    (by simpa only [Fintype.card_fin] using size) M rank fit
  dsimp only [t] at width
  omega

theorem critical_altered_edit_deficit {K : Type} [Lean.Grind.Field K] {k : ℕ} (hk : 3≤k)
    (G : SimpleGraph (Fin (SimpleGraph.diagonalRamsey k-1))) [DecidableRel G.Adj]
    (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k)
    (M : Fin (SimpleGraph.diagonalRamsey k-1) → Fin (SimpleGraph.diagonalRamsey k-1) → K)
    (r s : ℕ) (rank : FactorRankAtMost r M) (gap : r+s≤(k-3)/2) :
    (SimpleGraph.diagonalRamsey k-1)*2^s <
      2*errorCount (fun x y => decide (G.Adj x y)) M Finset.univ.toList+
      (SimpleGraph.diagonalRamsey k-1) := by
  let S := (Finset.univ : Finset (Fin (SimpleGraph.diagonalRamsey k-1))).toList
  let t := (k-3)/2
  have scale : 2*t+3≤k := by dsimp only [t]; omega
  have size : k*2^t≤SimpleGraph.diagonalRamsey k-1 :=
    Nat.le_sub_one_of_lt (scaled_alteration_three t k scale)
  have length_eq : S.length=SimpleGraph.diagonalRamsey k-1 := by
    simp only [S,Finset.length_toList,Finset.card_univ,Fintype.card_fin]
  have sym : ∀ x y,decide (G.Adj x y)=decide (G.Adj y x) :=
    fun x y => decide_eq_decide.mpr (G.adj_comm x y)
  have bound := avoiding_field_errors (fun x y => decide (G.Adj x y)) sym M S k t r s
    (by omega) (by simpa only [length_eq] using size) gap (cliqueFree_avoids_lists G red blue S) rank
  simpa only [length_eq] using bound

end Erdos77CriticalFieldRank

#print axioms Erdos77CriticalFieldRank.critical_altered_width
#print axioms Erdos77CriticalFieldRank.critical_altered_edit_deficit
