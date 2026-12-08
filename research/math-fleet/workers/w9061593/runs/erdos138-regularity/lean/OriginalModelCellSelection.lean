import Mathlib

namespace OMA.OriginalChartCover
open Finset
open scoped BigOperators

/-- From the complete lists, select one actual model on a nonempty
original cell. The score is summed over *all* its sites. The same finite
index can represent different candidate models on the different cells. -/
theorem choose_original_model_cell {I : Type*} [Fintype I] [Nonempty I]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    {N : ℕ} [NeZero N] (marked : ∀ i, Finset (X i))
    (score : ∀ i, Fin N → X i → ℝ) {β μ : ℝ}
    (nonnegative : ∀ i a x, 0 ≤ score i a x)
    (covered : ∀ i x, x ∈ marked i → ∃ a, β ≤ score i a x)
    (mass : μ*(∑ i, (Fintype.card (X i) : ℝ)) ≤ β*(∑ i, ((marked i).card : ℝ))) :
    ∃ (i : I) (a : Fin N), 0 < Fintype.card (X i) ∧
      (μ / (N : ℝ))*(Fintype.card (X i) : ℝ) ≤ ∑ x, score i a x := by
  classical
  have localMass (i : I) :
      β*((marked i).card : ℝ) ≤ ∑ a, ∑ x, score i a x := by
    calc
      β*((marked i).card : ℝ) = ∑ _x ∈ marked i, β := by simp [mul_comm]
      _ ≤ ∑ x ∈ marked i, ∑ a, score i a x := by
        apply sum_le_sum
        intro x hx
        obtain ⟨a, good⟩ := covered i x hx
        exact good.trans (single_le_sum (fun b _ => nonnegative i b x) (mem_univ a))
      _ ≤ ∑ x, ∑ a, score i a x :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ =>
          sum_nonneg (fun a _ => nonnegative i a x))
      _ = _ := sum_comm
  have total := Finset.sum_le_sum (s := univ) (fun i _ => localMass i)
  rw [← mul_sum] at total
  by_contra! absent
  have poor (i : I) (a : Fin N) : (∑ x, score i a x) <
      (μ / (N : ℝ))*(Fintype.card (X i) : ℝ) := absent i a Fintype.card_pos
  have cut (i : I) : (∑ a, ∑ x, score i a x) < μ*(Fintype.card (X i) : ℝ) := by
    calc
      _ < ∑ _a : Fin N, (μ / (N : ℝ))*(Fintype.card (X i) : ℝ) :=
        sum_lt_sum (fun a _ => (poor i a).le)
          ⟨Classical.choice (inferInstance : Nonempty (Fin N)), mem_univ _, poor i _⟩
      _ = _ := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        have npos : (N : ℝ) ≠ 0 := by
          exact_mod_cast (NeZero.ne N)
        field_simp [npos] <;> ring
  have strict : (∑ i, ∑ a, ∑ x, score i a x) < ∑ i, μ*(Fintype.card (X i) : ℝ) :=
    sum_lt_sum (fun i _ => (cut i).le)
      ⟨Classical.choice (inferInstance : Nonempty I), mem_univ _, cut _⟩
  rw [← mul_sum] at strict
  exact (not_lt_of_ge (mass.trans total)) strict

end OMA.OriginalChartCover
