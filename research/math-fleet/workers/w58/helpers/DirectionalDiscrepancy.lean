import Mathlib

/-!
# Counting squares across two coordinate layers

Fix a cube direction and restrict the transverse cube to the sites whose
crossing edges are present. A transverse edge contributes a full square
precisely when it occurs in both horizontal layers.
-/

namespace W58.Erdos86

variable {E : Type*} [DecidableEq E]

/-- Edges missing from both layers are the exact slack in the overlap bound. -/
theorem layer_count (base lower upper : Finset E)
    (hl : lower ⊆ base) (hu : upper ⊆ base) :
    lower.card + upper.card + (base \ (lower ∪ upper)).card =
      base.card + (lower ∩ upper).card := by
  have hcover := Finset.card_sdiff_add_card_eq_card (Finset.union_subset hl hu)
  have hinc := Finset.card_union_add_card_inter lower upper
  omega

/-- Expected edge count at density ρ minus the actual edge count on the paired sites. -/
noncomputable def inducedDeficit (ρ : ℝ) (sites : ℕ) (base lower upper : Finset E) : ℝ :=
  ρ * (sites + 2 * (base.card : ℝ)) - (sites + (lower.card : ℝ) + (upper.card : ℝ))

theorem square_deficit_identity (ρ : ℝ) (sites : ℕ) (base lower upper : Finset E)
    (hl : lower ⊆ base) (hu : upper ⊆ base) :
    ((lower ∩ upper).card : ℝ) =
      (2 * ρ - 1) * base.card - (1 - ρ) * sites +
        (base \ (lower ∪ upper)).card - inducedDeficit ρ sites base lower upper := by
  have h : (lower.card : ℝ) + upper.card + (base \ (lower ∪ upper)).card =
      base.card + ((lower ∩ upper).card : ℝ) := by
    exact_mod_cast layer_count base lower upper hl hu
  unfold inducedDeficit
  linarith [h]

/-- Sum the local inequalities with a uniform upper bound D on the raw deficits.
M is the number of edges in the full transverse cube. -/
theorem direction_sum_bound {n : ℕ} (ρ M D : ℝ) (sites base squares : Fin n → ℝ)
    (hρ : 0 ≤ 2 * ρ - 1)
    (hmass : (2 * ρ - 1) * (n * M) ≤ ∑ i, base i)
    (hlocal : ∀ i, (2 * ρ - 1) * base i - (1 - ρ) * sites i - D ≤ squares i) :
    (2 * ρ - 1) ^ 2 * (n * M) - (1 - ρ) * (∑ i, sites i) - n * D ≤
      ∑ i, squares i := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlocal i)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hweighted := mul_le_mul_of_nonneg_left hmass hρ
  nlinarith only [hweighted, hsum]

#print axioms layer_count
#print axioms square_deficit_identity
#print axioms direction_sum_bound

end W58.Erdos86
