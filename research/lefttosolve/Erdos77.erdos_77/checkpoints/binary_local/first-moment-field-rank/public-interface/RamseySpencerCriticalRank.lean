module
public import RamseySpencerCanonical
public import RamseyCliqueListBridge
public import RamseyCriticalEditDeficit
public import RamseyOrdinaryFactorRank

public section

namespace Erdos77Spencer

open Erdos77CriticalFieldRank Erdos77FactorRigidity

/-- At every even k≥248, all avoiding graphs of maximum order have
ordinary rank at least k/2 over every field, with arbitrary diagonal. -/
theorem even_critical_matrix_rank {K : Type} [Field K] (t : ℕ) (large : 123≤t)
    (G : SimpleGraph (Fin (SimpleGraph.diagonalRamsey (2*t+2)-1))) [DecidableRel G.Adj]
    (red : G.CliqueFree (2*t+2)) (blue : Gᶜ.CliqueFree (2*t+2))
    (M : Matrix (Fin (SimpleGraph.diagonalRamsey (2*t+2)-1)) (Fin (SimpleGraph.diagonalRamsey (2*t+2)-1)) K)
    (fit : ∀ x y,x≠y → M x y=if G.Adj x y then 1 else 0) : t+1≤M.rank := by
  have size := Nat.le_sub_one_of_lt (even_diagonal_above_alteration_boundary t large)
  exact cliqueFree_host_forces_width G (2*t+2) t M.rank (by omega) red blue
    (by simpa only [Fintype.card_fin] using size) (fun x y => M x y)
    (Erdos77OrdinaryRank.factor_of_rank M) fit

/-- If rank plus s is at most k/2−1, the full edit cost on the critical
graph exceeds (2^s−1)N/2 unordered pairs. -/
theorem even_critical_matrix_edits {K : Type} [Field K] (t : ℕ) (large : 123≤t)
    (G : SimpleGraph (Fin (SimpleGraph.diagonalRamsey (2*t+2)-1))) [DecidableRel G.Adj]
    (red : G.CliqueFree (2*t+2)) (blue : Gᶜ.CliqueFree (2*t+2))
    (M : Matrix (Fin (SimpleGraph.diagonalRamsey (2*t+2)-1)) (Fin (SimpleGraph.diagonalRamsey (2*t+2)-1)) K)
    (s : ℕ) (gap : M.rank+s≤t) :
    (SimpleGraph.diagonalRamsey (2*t+2)-1)*2^s <
      2*errorCount (fun x y => decide (G.Adj x y)) (fun x y => M x y) Finset.univ.toList+
      (SimpleGraph.diagonalRamsey (2*t+2)-1) := by
  let S := (Finset.univ : Finset (Fin (SimpleGraph.diagonalRamsey (2*t+2)-1))).toList
  have len : S.length = SimpleGraph.diagonalRamsey (2*t+2)-1 := by
    simp only [S,Finset.length_toList,Finset.card_univ,Fintype.card_fin]
  have size := Nat.le_sub_one_of_lt (even_diagonal_above_alteration_boundary t large)
  have sym : ∀ x y,decide (G.Adj x y)=decide (G.Adj y x) := fun x y => decide_eq_decide.mpr (G.adj_comm x y)
  have h := avoiding_field_errors (fun x y => decide (G.Adj x y)) sym (fun x y => M x y) S
    (2*t+2) t M.rank s (by omega) (by simpa only [len] using size) gap
    (cliqueFree_avoids_lists G red blue S) (Erdos77OrdinaryRank.factor_of_rank M)
  simpa only [len] using h

end Erdos77Spencer

#print axioms Erdos77Spencer.even_critical_matrix_rank
#print axioms Erdos77Spencer.even_critical_matrix_edits
