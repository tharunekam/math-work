import SidonRepairDensityTransfer
import SparseDifferenceCase

/-!
# Sparse hard insertions

Transfers lower-density sparsity of insertions requiring many deletions to the Sidon liminf.
-/

namespace SidonSparseHardCase

open Set Filter SidonRepairDensityTransfer

/-- Erdős 1191(i) for any infinite Sidon set for which a fixed finite
deletion budget suffices outside a missing-point set of lower density zero. -/
theorem liminf_zero_of_sparse_hard_insertions (S : Set ℕ) (inf : S.Infinite)
    (sid : IsSidon S) (K : ℕ)
    (sparse : ∀ C N : ℕ, ∃ W ≥ N, C*(hardMarks S K W).card < W) :
    liminf (fun x : ℕ ↦ ENNReal.ofReal
      ((S ∩ Icc 1 x).ncard / (x:ℝ)^(1/2:ℝ) * Real.log x^(1/2:ℝ))) atTop = 0 := by
  apply SparseDifferenceCase.liminf_zero_of_sparse_differences S inf sid
  intro C N
  let r := 8*C+1
  obtain ⟨N₀, budget⟩ := eventually_scaled_budget inf sid K r (by dsimp [r]; omega)
  obtain ⟨W, hW, small⟩ := sparse r (max N N₀)
  refine ⟨W, (Nat.le_max_left _ _).trans hW, ?_⟩
  have bound := budget W ((Nat.le_max_right _ _).trans hW)
  dsimp [r] at small bound
  by_contra! high
  nlinarith only [small,bound,high,Nat.zero_le (ConcreteSidonBlocks.diffCard S W),Nat.zero_le W]

end SidonSparseHardCase
