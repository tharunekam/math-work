module
public import RamseySpencerCanonical
public import RamseyCliqueListBridge
public import RamseyCriticalEditDeficit
public import RamseyOrdinaryFactorRank

public section

namespace Erdos77Spencer

open Erdos77CriticalFieldRank Erdos77FactorRigidity

/-- The exact dyadic cutoff forces at least that many independent matrix
coordinates in every critical graph, over every field with arbitrary diagonal. -/
theorem critical_matrix_rank_exact {K : Type} [Field K] (k : ℕ) (hk : 2≤k)
    (G : SimpleGraph (Fin (SimpleGraph.diagonalRamsey k-1))) [DecidableRel G.Adj]
    (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k)
    (M : Matrix (Fin (SimpleGraph.diagonalRamsey k-1)) (Fin (SimpleGraph.diagonalRamsey k-1)) K)
    (fit : ∀ x y,x≠y → M x y=if G.Adj x y then 1 else 0) : Erdos77RamseyEntropy.spencerFirstBad k≤M.rank := by
  by_cases zero : Erdos77RamseyEntropy.spencerFirstBad k=0
  · rw [zero]; exact Nat.zero_le _
  let t := Erdos77RamseyEntropy.spencerFirstBad k-1
  have size := Nat.le_sub_one_of_lt (scaled_diagonal_spencer_exact k t hk (by dsimp [t]; omega))
  have width := cliqueFree_host_forces_width G k t M.rank (by omega) red blue
    (by simpa only [Fintype.card_fin] using size) (fun x y => M x y)
    (Erdos77OrdinaryRank.factor_of_rank M) fit
  dsimp only [t] at width
  omega

/-- Rank plus s below the exact attainable index forces more than
N(2^s−1)/2 erroneous unordered pairs on the same critical graph. -/
theorem critical_matrix_edits_exact {K : Type} [Field K] (k : ℕ) (hk : 2≤k)
    (G : SimpleGraph (Fin (SimpleGraph.diagonalRamsey k-1))) [DecidableRel G.Adj]
    (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k)
    (M : Matrix (Fin (SimpleGraph.diagonalRamsey k-1)) (Fin (SimpleGraph.diagonalRamsey k-1)) K)
    (s : ℕ) (gap : M.rank+s<Erdos77RamseyEntropy.spencerFirstBad k) :
    (SimpleGraph.diagonalRamsey k-1)*2^s <
      2*errorCount (fun x y => decide (G.Adj x y)) (fun x y => M x y) Finset.univ.toList+
      (SimpleGraph.diagonalRamsey k-1) := by
  let S := (Finset.univ : Finset (Fin (SimpleGraph.diagonalRamsey k-1))).toList
  let t := Erdos77RamseyEntropy.spencerFirstBad k-1
  have len : S.length=SimpleGraph.diagonalRamsey k-1 := by
    simp only [S,Finset.length_toList,Finset.card_univ,Fintype.card_fin]
  have size := Nat.le_sub_one_of_lt (scaled_diagonal_spencer_exact k t hk (by dsimp [t]; omega))
  have sym : ∀ x y,decide (G.Adj x y)=decide (G.Adj y x) := fun x y => decide_eq_decide.mpr (G.adj_comm x y)
  have h := avoiding_field_errors (fun x y => decide (G.Adj x y)) sym (fun x y => M x y) S
    k t M.rank s (by omega) (by simpa only [len] using size) (by dsimp [t]; omega)
    (cliqueFree_avoids_lists G red blue S) (Erdos77OrdinaryRank.factor_of_rank M)
  simpa only [len] using h

end Erdos77Spencer

#print axioms Erdos77Spencer.critical_matrix_rank_exact
#print axioms Erdos77Spencer.critical_matrix_edits_exact
