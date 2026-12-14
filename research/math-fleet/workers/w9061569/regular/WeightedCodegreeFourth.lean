import Mathlib

open scoped BigOperators

namespace Erdos552

theorem weighted_codegree_square {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ι → ι → ℝ) (i k : ι)
    (h : ∀ j l, j ≠ l → (B i j * B k j) * (B i l * B k l) = 0) :
    (∑ j, B i j * B k j)^2 = ∑ j, (B i j)^2 * (B k j)^2 := by
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mul_sum]
  calc
    _ = (B i j * B k j) * (B i j * B k j) := by
      apply Finset.sum_eq_single j
      · intro l hl hlj
        exact h j l (Ne.symm hlj)
      · intro hnj
        exact False.elim (hnj hj)
    _ = _ := by ring

theorem weighted_codegree_fourth {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ι → ι → ℝ)
    (hs : ∀ i j, (B i j)^2 = (B j i)^2)
    (h : ∀ i k, i ≠ k → ∀ j l, j ≠ l →
      (B i j * B k j) * (B i l * B k l) = 0) :
    (∑ i, ∑ k, (∑ j, B i j * B k j)^2) =
      2*(∑ i, (∑ j, (B i j)^2)^2) - ∑ i, ∑ j, (B i j)^4 := by
  let row : ι → ℝ := fun i => ∑ j, (B i j)^2
  have hpoint (i k : ι) :
      (∑ j, B i j * B k j)^2 =
        (∑ j, (B i j)^2 * (B k j)^2) +
          (if i = k then row i ^ 2 - ∑ j, (B i j)^4 else 0) := by
    by_cases hik : i = k
    · subst k
      rw [if_pos rfl]
      have h1 : (∑ j, B i j * B i j) = row i := by
        unfold row
        apply Finset.sum_congr rfl
        intro j _
        ring
      have h2 : (∑ j, (B i j)^2 * (B i j)^2) = ∑ j, (B i j)^4 := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [h1,h2]
      ring
    · rw [if_neg hik, add_zero]
      exact weighted_codegree_square B i k (h i k hik)
  have hthird :
      (∑ i, ∑ k, ∑ j, (B i j)^2 * (B k j)^2) =
        ∑ j, (row j)^2 := by
    calc
      _ = ∑ i, ∑ j, ∑ k, (B i j)^2 * (B k j)^2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
      _ = ∑ j, ∑ i, ∑ k, (B i j)^2 * (B k j)^2 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        have hcol : (∑ i, (B i j)^2) = row j := by
          unfold row
          exact Finset.sum_congr rfl (fun i _ => hs i j)
        calc
          _ = ∑ i, (B i j)^2 * (∑ k, (B k j)^2) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.mul_sum]
          _ = (∑ i, (B i j)^2) * (∑ k, (B k j)^2) := by
            rw [Finset.sum_mul]
          _ = _ := by rw [hcol]; ring
  calc
    _ = ∑ i, ∑ k, ((∑ j, (B i j)^2 * (B k j)^2) +
        (if i = k then row i ^ 2 - ∑ j, (B i j)^4 else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_congr rfl (fun k _ => hpoint i k)
    _ = (∑ i, ∑ k, ∑ j, (B i j)^2 * (B k j)^2) +
        (∑ i, ((row i)^2 - (∑ j, (B i j)^4))) := by
      simp [Finset.sum_add_distrib]
    _ = _ := by
      rw [hthird, Finset.sum_sub_distrib]
      unfold row
      ring

end Erdos552

#print axioms Erdos552.weighted_codegree_square
#print axioms Erdos552.weighted_codegree_fourth
