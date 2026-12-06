import OMAStatements.S_oeis_a085807

open scoped BigOperators

namespace MathFleet.W853

private theorem distance_second (i j : ℕ) :
    |((i : ℝ) + 1) - j| + |((i : ℝ) - 1) - j| - 2 * |(i : ℝ) - j| =
      if i = j then 2 else 0 := by
  rcases lt_trichotomy i j with h | h | h
  · have hs : (i : ℝ) + 1 ≤ j := by exact_mod_cast (show i + 1 ≤ j by omega)
    rw [if_neg (Nat.ne_of_lt h), abs_of_nonpos (sub_nonpos.mpr hs),
      abs_of_nonpos (show ((i : ℝ) - 1) - j ≤ 0 by linarith),
      abs_of_nonpos (show (i : ℝ) - j ≤ 0 by linarith)]
    ring
  · subst j
    rw [if_pos rfl, show ((i : ℝ) + 1) - i = 1 by ring,
      show ((i : ℝ) - 1) - i = -1 by ring]
    norm_num
  · have hs : (j : ℝ) + 1 ≤ i := by exact_mod_cast (show j + 1 ≤ i by omega)
    rw [if_neg (Nat.ne_of_gt h),
      abs_of_nonneg (show 0 ≤ ((i : ℝ) + 1) - j by linarith),
      abs_of_nonneg (show 0 ≤ ((i : ℝ) - 1) - j by linarith),
      abs_of_nonneg (show 0 ≤ (i : ℝ) - j by linarith)]
    ring

/-- The middle second difference of the distance potential recovers twice the site weight. -/
theorem path_potential_second_difference {n : ℕ} (u : Fin n → ℝ) (i : Fin n) :
    let g : ℝ → ℝ := fun s => ∑ j : Fin n, |s - (j.val : ℝ)| * u j
    g ((i.val : ℝ) + 1) + g ((i.val : ℝ) - 1) - 2 * g (i.val : ℝ) = 2 * u i := by
  classical
  dsimp only
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ j : Fin n, if i = j then 2 * u i else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      have h := distance_second i.val j.val
      by_cases hij : i = j
      · subst j
        rw [if_pos rfl] at h ⊢
        linear_combination u i * h
      · have hval : i.val ≠ j.val := fun he => hij (Fin.ext he)
        rw [if_neg hval] at h
        rw [if_neg hij]
        linear_combination u j * h
    _ = 2 * u i := by simp

end MathFleet.W853
