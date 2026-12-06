import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace W390CubicSauer

open scoped BigOperators

/-- One more than the exact Sauer bound for a family with VC dimension at most three. -/
def rowCount (q : ℕ) : ℕ :=
  1 + ∑ i ∈ Finset.range 4, q.choose i

private theorem twice_choose_two (q : ℕ) :
    2 * q.choose 2 + q = q ^ 2 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.choose_succ_succ]
    simp only [Nat.choose_one_right, Nat.succ_eq_add_one]
    nlinarith only [ih]

/-- The first four binomial coefficients have an exact cubic numerator. -/
theorem six_mul_sum_choose_four (q : ℕ) :
    6 * (∑ i ∈ Finset.range 4, q.choose i) = q ^ 3 + 5 * q + 6 := by
  induction q with
  | zero => simp [Finset.sum_range_succ]
  | succ q ih =>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
      Nat.choose_one_right, Nat.choose_succ_succ, Nat.succ_eq_add_one, zero_add] at ih ⊢
    nlinarith only [ih, twice_choose_two q]

theorem rowCount_pos (q : ℕ) : 0 < rowCount q := by
  unfold rowCount
  omega

theorem sum_lt_rowCount (q : ℕ) :
    (∑ i ∈ Finset.range 4, q.choose i) < rowCount q := by
  unfold rowCount
  omega

/-- The explicit strict Sauer threshold fits within the cube once q is at least two. -/
theorem rowCount_le_cube (q : ℕ) (hq : 2 ≤ q) : rowCount q ≤ q ^ 3 := by
  have hsquare : 4 ≤ q * q := Nat.mul_le_mul hq hq
  have hcube : 4 * q ≤ q ^ 3 := by
    calc
      4 * q ≤ (q * q) * q := Nat.mul_le_mul_right q hsquare
      _ = q ^ 3 := by ring
  have identity := six_mul_sum_choose_four q
  unfold rowCount
  omega

end W390CubicSauer
