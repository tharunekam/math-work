import CliqueDistance
import CliqueSchurMatrix
import CliqueSchurLift
import Mathlib.LinearAlgebra.Matrix.Rank

namespace CliqueDistance

variable {K : Type*} [Field K]

/-- Every finite rank budget has a feasible matrix, including rank zero. -/
theorem has_score {ι : Type*} [Fintype ι] (score : Matrix ι ι K → ℕ) (k : ℕ) :
    ∃ n : ℕ, ∃ M : Matrix ι ι K, M.rank ≤ k ∧ score M = n :=
  ⟨score 0, 0, by simp, rfl⟩

noncomputable def best {ι : Type*} [Fintype ι] (score : Matrix ι ι K → ℕ) (k : ℕ) : ℕ := by
  classical
  exact Nat.find (has_score score k)

theorem attained {ι : Type*} [Fintype ι] (score : Matrix ι ι K → ℕ) (k : ℕ) :
    ∃ M : Matrix ι ι K, M.rank ≤ k ∧ score M = best score k := by
  classical
  exact Nat.find_spec (has_score score k)

theorem best_le {ι : Type*} [Fintype ι] (score : Matrix ι ι K → ℕ) (k : ℕ)
    (M : Matrix ι ι K) (hr : M.rank ≤ k) : best score k ≤ score M := by
  classical
  exact Nat.find_min' (has_score score k) ⟨M,hr,rfl⟩

variable {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]

noncomputable def outsideCost (A : Matrix ι ι K) (M : Matrix ι ι K) : ℕ :=
  (errors A M).card

/-- This counts the three disjoint classes of unordered erroneous pairs.
The target on the old vertices is A, the cross target is zero, and all
distinct pairs of new vertices have target one in both orientations. -/
noncomputable def extensionCost (A : Matrix ι ι K) (M : Whole ι κ K) : ℕ :=
  outsideCost A (oldBlock M) + (errors (fun _ _ => 1) (newBlock M)).card + crossingCount M

/-- The lower bound and support rigidity for any individual candidate. -/
theorem candidate_bound (A : Matrix ι ι K) (k : ℕ) (M : Whole ι κ K)
    (hr : M.rank ≤ k+1) :
    let small := min (best (outsideCost A) k)
      ((insidePairs κ).card + best (outsideCost A) (k+1))
    small ≤ extensionCost A M ∧
      (extensionCost A M ≤ small → crossingCount M = 0 ∧
        ((errors (fun _ _ => 1) (newBlock M)).card = 0 ∨
          (errors (fun _ _ => 1) (newBlock M)).card = (insidePairs κ).card)) := by
  classical
  have hp := inside_partition M
  have hi : (errors (fun _ _ => 1) (newBlock M)).card ≤ (insidePairs κ).card := by omega
  have oldrank : (oldBlock M).rank ≤ M.rank := M.rank_submatrix_le Sum.inl Sum.inl
  apply CliqueComponents.edit_dichotomy _ _ _ _ _ _ hi
    (best_le (outsideCost A) _ (oldBlock M) (oldrank.trans hr))
  intro budget not_all
  obtain ⟨u,v,_,huv,he⟩ := exists_schur A M budget not_all
  have pivotrank : (schur M u v).rank + 1 ≤ M.rank :=
    CliqueSchurMatrix.rank_schur_correction M Sum.inl Sum.inl (Sum.inr u) (Sum.inr v) huv
  have r : (schur M u v).rank ≤ k := by omega
  exact (best_le (outsideCost A) k (schur M u v) r).trans he

/-- The common block-diagonal extension, with constant value z on the entire
new clique block. Its diagonal values are free in the objective. -/
def attach (M : Matrix ι ι K) (z : K) : Whole ι κ K :=
  Matrix.fromBlocks M 0 0 (fun _ _ => z)

theorem old_attach (M : Matrix ι ι K) (z : K) :
    oldBlock (attach (κ := κ) M z) = M := rfl

theorem new_attach (M : Matrix ι ι K) (z : K) :
    newBlock (attach (κ := κ) M z) = (fun _ _ => z) := rfl

theorem cross_attach (M : Matrix ι ι K) (z : K) :
    crossingCount (attach (κ := κ) M z) = 0 := by
  classical
  simp [crossingCount, cross, attach, Matrix.fromBlocks]

theorem cost_attach_one (A M : Matrix ι ι K) :
    extensionCost A (attach (κ := κ) M 1) = outsideCost A M := by
  classical
  simp [extensionCost, old_attach, new_attach, cross_attach, errors]

theorem cost_attach_zero (A M : Matrix ι ι K) :
    extensionCost A (attach (κ := κ) M 0) = outsideCost A M + (insidePairs κ).card := by
  classical
  simp [extensionCost, old_attach, new_attach, cross_attach, errors, insidePairs]

/-- Exact graph-level distance for arbitrary field entries and both directed
orientations. The old target can even be asymmetric. Its zero-one symmetric
specialization is the adjacency matrix of any finite simple graph. -/
theorem exact_clique (A : Matrix ι ι K) (k : ℕ) :
    best (extensionCost (κ := κ) A) (k+1) =
      min (best (outsideCost A) k)
        ((Fintype.card κ).choose 2 + best (outsideCost A) (k+1)) := by
  classical
  rw [← card_inside_pairs (κ := κ)]
  apply le_antisymm
  · apply le_min
    · obtain ⟨M,hr,hc⟩ := attained (outsideCost A) k
      have lift : (attach (κ := κ) M 1).rank ≤ k+1 :=
        (CliqueSchurLift.pad_clique_rank_le (J := κ) M).trans (Nat.add_le_add_right hr 1)
      exact (best_le (extensionCost A) _ _ lift).trans_eq ((cost_attach_one (κ := κ) A M).trans hc)
    · obtain ⟨M,hr,hc⟩ := attained (outsideCost A) (k+1)
      have lift : (attach (κ := κ) M 0).rank ≤ k+1 :=
        (CliqueSchurLift.pad_zero_rank_le (J := κ) M).trans hr
      have cost := best_le (extensionCost A) _ _ lift
      rw [cost_attach_zero, hc] at cost
      simpa only [Nat.add_comm (best (outsideCost A) (k+1)) (insidePairs κ).card] using cost
  · obtain ⟨M,hr,hc⟩ := attained (extensionCost (κ := κ) A) (k+1)
    exact ((candidate_bound A k M hr).1).trans_eq hc

/-- Every optimum has zero crossing errors and either zero or all internal
errors. Tied minima on the two branches are included. -/
theorem optimum_support (A : Matrix ι ι K) (k : ℕ) (M : Whole ι κ K)
    (hr : M.rank ≤ k+1) (optimal : extensionCost A M = best (extensionCost A) (k+1)) :
    crossingCount M = 0 ∧ ((errors (fun _ _ => 1) (newBlock M)).card = 0 ∨
      (errors (fun _ _ => 1) (newBlock M)).card = (Fintype.card κ).choose 2) := by
  rw [← card_inside_pairs (κ := κ)]
  apply (candidate_bound A k M hr).2
  rw [optimal, exact_clique, card_inside_pairs]

end CliqueDistance

#print axioms CliqueDistance.has_score
#print axioms CliqueDistance.attained
#print axioms CliqueDistance.best_le
#print axioms CliqueDistance.candidate_bound
#print axioms CliqueDistance.old_attach
#print axioms CliqueDistance.new_attach
#print axioms CliqueDistance.cross_attach
#print axioms CliqueDistance.cost_attach_one
#print axioms CliqueDistance.cost_attach_zero
#print axioms CliqueDistance.exact_clique
#print axioms CliqueDistance.optimum_support
