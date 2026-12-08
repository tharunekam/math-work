module
public import RamseyCriticalFactorization
public import RamseyOrdinaryFactorRank

@[expose] public section

namespace Erdos77CriticalFieldRank

open Erdos77FactorRigidity

/-- Every two-color Ramsey-critical graph forces matrix rank at least
floor(k/2)-1 over each field, even when its diagonal entries are arbitrary. -/
theorem critical_matrix_rank {K : Type} [Field K] {k : ℕ} (hk : 4≤k)
    (G : SimpleGraph (Fin (SimpleGraph.diagonalRamsey k-1))) [DecidableRel G.Adj]
    (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k)
    (M : Matrix (Fin (SimpleGraph.diagonalRamsey k-1)) (Fin (SimpleGraph.diagonalRamsey k-1)) K)
    (fit : ∀ x y,x≠y → M x y=if G.Adj x y then 1 else 0) :
    k/2-1≤M.rank :=
  critical_factor_width hk G red blue (fun x y => M x y) M.rank
    (Erdos77OrdinaryRank.factor_of_rank M) fit

theorem exists_critical_high_rank (K : Type) [Field K] (k : ℕ) (hk : 4≤k) :
    ∃ G : SimpleGraph (Fin (SimpleGraph.diagonalRamsey k-1)),
      G.CliqueFree k ∧ Gᶜ.CliqueFree k ∧
      ∀ M : Matrix (Fin (SimpleGraph.diagonalRamsey k-1)) (Fin (SimpleGraph.diagonalRamsey k-1)) K,
        (∀ x y,x≠y → (G.Adj x y → M x y=1) ∧ (¬G.Adj x y → M x y=0)) →
          k/2-1≤M.rank := by
  classical
  obtain ⟨G,red,blue⟩ := Erdos77Bounds.exists_critical_graph (k:=k) (by omega)
  refine ⟨G,red,blue,?_⟩
  intro M entries
  apply critical_matrix_rank hk G red blue M
  intro x y ne
  by_cases edge : G.Adj x y
  · simpa only [if_pos edge] using (entries x y ne).1 edge
  · simpa only [if_neg edge] using (entries x y ne).2 edge

end Erdos77CriticalFieldRank

#print axioms Erdos77CriticalFieldRank.critical_matrix_rank
#print axioms Erdos77CriticalFieldRank.exists_critical_high_rank
