import Mathlib

namespace Erdos203Work.RegisteredRectangleBudget

/-- The odd integers beginning with 11 majorize the unhandled prime degrees. -/
theorem odd_tail_term (n : ℕ) :
    1 / (2 * (n : ℚ) + 11)^2 ≤
      (1 / 4 : ℚ) * (1 / ((n : ℚ) + 5) - 1 / ((n : ℚ) + 6)) := by
  have h : 4 * ((n : ℚ) + 5) * ((n : ℚ) + 6) ≤ (2 * (n : ℚ) + 11)^2 := by
    nlinarith
  calc
    1 / (2 * (n : ℚ) + 11)^2 ≤ 1 / (4 * ((n : ℚ) + 5) * ((n : ℚ) + 6)) :=
      one_div_le_one_div_of_le (by positivity) h
    _ = _ := by
      field_simp
      <;> ring

theorem finite_odd_tail (n : ℕ) :
    (∑ j ∈ Finset.range n, 1 / (2 * (j : ℚ) + 11)^2) ≤
      (1 / 4 : ℚ) * (1 / 5 - 1 / ((n : ℚ) + 5)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Finset.sum_range_succ]
      calc
        _ ≤ (1 / 4 : ℚ) * (1 / 5 - 1 / ((n : ℚ) + 5)) +
              (1 / 4 : ℚ) * (1 / ((n : ℚ) + 5) - 1 / ((n : ℚ) + 6)) :=
          add_le_add ih (odd_tail_term n)
        _ = _ := by
          have hc : ((n.succ : ℕ) : ℚ) + 5 = (n : ℚ) + 6 := by push_cast; ring
          rw [hc]
          ring

theorem finite_odd_tail_lt_twentieth (n : ℕ) :
    (∑ j ∈ Finset.range n, 1 / (2 * (j : ℚ) + 11)^2) < (1 / 20 : ℚ) := by
  have h := finite_odd_tail n
  have hp : 0 < 1 / ((n : ℚ) + 5) := by positivity
  linarith

/-- Arithmetic after the independent mod-4,3,5,7 sieve and order census. -/
theorem more_than_half_remains :
    (1 / 2 : ℚ) <
      (15 / 16) * (8 / 9) * (24 / 25) * (48 / 49) * (19 / 20) -
        4391462694265846968 / 18446744073709551616 := by norm_num

end Erdos203Work.RegisteredRectangleBudget
