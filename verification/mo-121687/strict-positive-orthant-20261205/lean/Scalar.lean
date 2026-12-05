import Mathlib

namespace MO121687Supplement

/-- The two binary specializations of the polynomial have different values. -/
theorem scalar_gap (n : ℕ) (hn : 3 ≤ n) :
    (1 / (n : ℝ)) ^ (2 * n - 2) <
      (((n : ℝ) - 1) / (n : ℝ)) ^ (2 * n - 2) - (1 / 2 : ℝ) ^ n := by
  by_cases hthree : n = 3
  · subst n
    norm_num
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
  have hnpos : (0 : ℝ) < n := by linarith
  have hbase : (3 / 4 : ℝ) ≤ ((n : ℝ) - 1) / n :=
    (le_div_iff₀ hnpos).2 (by linarith)
  have hsquare : (1 / 2 : ℝ) ≤ (((n : ℝ) - 1) / n) ^ 2 := calc
    (1 / 2 : ℝ) ≤ (3 / 4 : ℝ) ^ 2 := by norm_num
    _ ≤ (((n : ℝ) - 1) / n) ^ 2 := pow_le_pow_left₀ (by norm_num) hbase 2
  have hlarge : (1 / 2 : ℝ) ^ (n - 1) ≤
      (((n : ℝ) - 1) / n) ^ (2 * n - 2) := by
    rw [show 2 * n - 2 = 2 * (n - 1) by omega, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) hsquare _
  have hsmall : (1 / (n : ℝ)) ^ (2 * n - 2) < (1 / 2 : ℝ) ^ n := calc
    (1 / (n : ℝ)) ^ (2 * n - 2) < (1 / 2 : ℝ) ^ (2 * n - 2) :=
      pow_lt_pow_left₀ ((div_lt_iff₀ hnpos).2 (by linarith))
        (by positivity) (by omega)
    _ ≤ (1 / 2 : ℝ) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hhalf : (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) ^ (n - 1) * (1 / 2) := by
    calc
      (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) ^ ((n - 1) + 1) :=
        congrArg ((1 / 2 : ℝ) ^ ·) (by omega)
      _ = _ := pow_succ _ _
  linarith

end MO121687Supplement
