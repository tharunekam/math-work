import CliqueOptimum
import CliqueProfile

namespace CliqueDistance

variable {K : Type*} [Field K] {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]

/-- Rank zero fixes the entire matrix, including its diagonal. -/
theorem eq_zero_of_rank_le_zero {τ : Type*} [Fintype τ] (M : Matrix τ τ K) (hr : M.rank ≤ 0) : M = 0 := by
  classical
  ext x y
  change M x y = 0
  by_contra nz
  let r : Fin 1 → τ := fun _ => x
  let c : Fin 1 → τ := fun _ => y
  let B := M.submatrix r c
  have det : B.det ≠ 0 := by
    simpa [B, r, c, Matrix.det_fin_one, Matrix.submatrix] using nz
  have one : B.rank = 1 := by
    simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero det
  have small : B.rank ≤ M.rank := M.rank_submatrix_le r c
  omega

theorem zero_budget {τ : Type*} [Fintype τ] (score : Matrix τ τ K → ℕ) : best score 0 = score 0 := by
  obtain ⟨M,hr,hc⟩ := attained score 0
  simpa only [eq_zero_of_rank_le_zero M hr] using hc.symm

/-- The rank-zero base of the clique recurrence counts all its internal pairs. -/
theorem exact_clique_zero (A : Matrix ι ι K) :
    best (extensionCost (κ := κ) A) 0 =
      (Fintype.card κ).choose 2 + best (outsideCost A) 0 := by
  classical
  obtain ⟨M,hr,hc⟩ := attained (extensionCost (κ := κ) A) 0
  have hz : M = 0 := eq_zero_of_rank_le_zero M hr
  have hblock : (0 : Whole ι κ K) = attach (0 : Matrix ι ι K) 0 := by
    ext x y
    cases x <;> cases y <;> rfl
  rw [hz,hblock,cost_attach_zero,card_inside_pairs] at hc
  rw [zero_budget (outsideCost A)]
  exact hc.symm.trans (Nat.add_comm _ _)

/-- The complete distance profile, with the zero-budget case included. -/
theorem distance_transform (A : Matrix ι ι K) :
    best (extensionCost (κ := κ) A) =
      CliqueProfile.insertClique ((Fintype.card κ).choose 2) (best (outsideCost A)) := by
  funext k
  cases k with
  | zero => exact exact_clique_zero A
  | succ k => exact exact_clique A k

end CliqueDistance

#print axioms CliqueDistance.eq_zero_of_rank_le_zero
#print axioms CliqueDistance.zero_budget
#print axioms CliqueDistance.exact_clique_zero
#print axioms CliqueDistance.distance_transform
