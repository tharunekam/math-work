import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Rank

namespace Erdos77InteractionRank

open scoped BigOperators

variable {n r : ℕ}

/-- Arbitrary real row and column offsets and `r` separable interactions.
The hypotheses place no sign restriction on the individual factors or offsets. -/
def HasInteractionForm (W : Matrix (Fin n) (Fin n) ℝ)
    (a b : Fin n → ℝ) (f g : Fin r → Fin n → ℝ) : Prop :=
  ∀ i j, W i j = a i + b j + ∑ t, f t i * g t j

/-- The first two intermediate coordinates encode the row and column offsets. -/
theorem factorization (W : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ)
    (f g : Fin r → Fin n → ℝ) (hform : HasInteractionForm W a b f g) :
    ∃ L : Matrix (Fin n) (Fin (r + 2)) ℝ, ∃ R : Matrix (Fin (r + 2)) (Fin n) ℝ,
      W = L * R := by
  let L : Matrix (Fin n) (Fin (r + 2)) ℝ :=
    fun i => Fin.cons (a i) (Fin.cons 1 (fun t : Fin r => f t i))
  let R : Matrix (Fin (r + 2)) (Fin n) ℝ :=
    fun t j => (Fin.cons 1 (Fin.cons (b j) (fun s : Fin r => g s j)) : Fin (r + 2) → ℝ) t
  refine ⟨L, R, ?_⟩
  funext i j
  rw [hform i j, Matrix.mul_apply]
  simp only [L, R, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_one, one_mul,
    add_assoc]

theorem rank_le_interactions_add_two (W : Matrix (Fin n) (Fin n) ℝ)
    (a b : Fin n → ℝ) (f g : Fin r → Fin n → ℝ) (hform : HasInteractionForm W a b f g) :
    W.rank ≤ r + 2 := by
  obtain ⟨L, R, h⟩ := factorization W a b f g hform
  rw [h]
  exact (Matrix.rank_mul_le_left L R).trans L.rank_le_width

/-- Nonnegative costs and strict row dominance give full rank, even when the
index type is empty. -/
theorem rank_eq_of_dominance (W : Matrix (Fin n) (Fin n) ℝ)
    (hnonneg : ∀ i j, 0 ≤ W i j)
    (hrow : ∀ i, (∑ j ∈ Finset.univ.erase i, W i j) < W i i) :
    W.rank = n := by
  have hnorm (i j : Fin n) : ‖W i j‖ = W i j := Real.norm_of_nonneg (hnonneg i j)
  have hdet : W.det ≠ 0 := det_ne_zero_of_sum_row_lt_diag (fun i => by
    simpa only [hnorm] using hrow i)
  simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet

theorem size_le_interactions_add_two (W : Matrix (Fin n) (Fin n) ℝ)
    (a b : Fin n → ℝ) (f g : Fin r → Fin n → ℝ) (hform : HasInteractionForm W a b f g)
    (hnonneg : ∀ i j, 0 ≤ W i j)
    (hrow : ∀ i, (∑ j ∈ Finset.univ.erase i, W i j) < W i i) :
    n ≤ r + 2 :=
  (rank_eq_of_dominance W hnonneg hrow).symm.le.trans
    (rank_le_interactions_add_two W a b f g hform)

/-- In a row switch between two hitters, all common costs cancel. -/
theorem size_le_of_strict_row_switches (W : Matrix (Fin n) (Fin n) ℝ)
    (a b : Fin n → ℝ) (f g : Fin r → Fin n → ℝ) (hform : HasInteractionForm W a b f g)
    (hnonneg : ∀ i j, 0 ≤ W i j) (common : Fin n → ℝ)
    (hisolates : ∀ i, common i + (∑ j ∈ Finset.univ.erase i, W i j) < common i + W i i) :
    n ≤ r + 2 :=
  size_le_interactions_add_two W a b f g hform hnonneg
    (fun i => (add_lt_add_iff_left (common i)).mp (hisolates i))

end Erdos77InteractionRank

#print axioms Erdos77InteractionRank.factorization
#print axioms Erdos77InteractionRank.rank_le_interactions_add_two
#print axioms Erdos77InteractionRank.rank_eq_of_dominance
#print axioms Erdos77InteractionRank.size_le_interactions_add_two
#print axioms Erdos77InteractionRank.size_le_of_strict_row_switches
