module
public import RamseyAlterationWidths
public import RamseyOrdinaryFactorRank

@[expose] public section

namespace Erdos77CriticalFieldRank

open Erdos77FactorRigidity

/-- Every two-color Ramsey-critical graph forces matrix rank at least
ceil(k/2)-1 over each field, even when its diagonal entries are arbitrary. -/
theorem critical_altered_matrix_rank {K : Type} [Field K] {k : ℕ} (hk : 3≤k)
    (G : SimpleGraph (Fin (SimpleGraph.diagonalRamsey k-1))) [DecidableRel G.Adj]
    (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k)
    (M : Matrix (Fin (SimpleGraph.diagonalRamsey k-1)) (Fin (SimpleGraph.diagonalRamsey k-1)) K)
    (fit : ∀ x y,x≠y → M x y=if G.Adj x y then 1 else 0) :
    (k+1)/2-1≤M.rank :=
  critical_altered_width hk G red blue (fun x y => M x y) M.rank
    (Erdos77OrdinaryRank.factor_of_rank M) fit

theorem exists_critical_altered_high_rank (K : Type) [Field K] (k : ℕ) (hk : 3≤k) :
    ∃ G : SimpleGraph (Fin (SimpleGraph.diagonalRamsey k-1)),
      G.CliqueFree k ∧ Gᶜ.CliqueFree k ∧
      ∀ M : Matrix (Fin (SimpleGraph.diagonalRamsey k-1)) (Fin (SimpleGraph.diagonalRamsey k-1)) K,
        (∀ x y,x≠y → (G.Adj x y → M x y=1) ∧ (¬G.Adj x y → M x y=0)) →
          (k+1)/2-1≤M.rank := by
  classical
  obtain ⟨G,red,blue⟩ := Erdos77Bounds.exists_critical_graph (k:=k) (by omega)
  refine ⟨G,red,blue,?_⟩
  intro M entries
  apply critical_altered_matrix_rank hk G red blue M
  intro x y ne
  by_cases edge : G.Adj x y
  · simpa only [if_pos edge] using (entries x y ne).1 edge
  · simpa only [if_neg edge] using (entries x y ne).2 edge

/-- Approximate ordinary rank on the very same critical graph. Each
unordered pair is counted once if either oriented entry disagrees. -/
theorem critical_altered_matrix_edits {K : Type} [Field K] {k : ℕ} (hk : 3≤k)
    (G : SimpleGraph (Fin (SimpleGraph.diagonalRamsey k-1))) [DecidableRel G.Adj]
    (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k)
    (M : Matrix (Fin (SimpleGraph.diagonalRamsey k-1)) (Fin (SimpleGraph.diagonalRamsey k-1)) K)
    (s : ℕ) (gap : M.rank+s≤(k-3)/2) :
    (SimpleGraph.diagonalRamsey k-1)*2^s <
      2*errorCount (fun x y => decide (G.Adj x y)) (fun x y => M x y) Finset.univ.toList+
      (SimpleGraph.diagonalRamsey k-1) :=
  critical_altered_edit_deficit hk G red blue (fun x y => M x y) M.rank s
    (Erdos77OrdinaryRank.factor_of_rank M) gap

end Erdos77CriticalFieldRank

#print axioms Erdos77CriticalFieldRank.critical_altered_matrix_rank
#print axioms Erdos77CriticalFieldRank.exists_critical_altered_high_rank

#print axioms Erdos77CriticalFieldRank.critical_altered_matrix_edits
