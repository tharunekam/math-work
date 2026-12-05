import SharpEulerReference

open scoped BigOperators

namespace MathFleet.W28.SharpEulerReference

/-- The exact positive-side gap of the reference sequence. -/
theorem reference_gap (s : ℝ) (hs : 1 < s) (r : ℕ) :
    (∏ i ∈ Finset.range r, s ^ (2 ^ i) / (s ^ (2 ^ i) + 1)) - (1 - 1 / s) =
      (1 - 1 / s) / (s ^ (2 ^ r) - 1) := by
  have hu : 1 < s ^ (2 ^ r) := by
    induction r with
    | zero => simpa using hs
    | succ r ih =>
      rw [pow_succ (2 : ℕ) r, pow_mul]
      nlinarith [sq_nonneg (s ^ (2 ^ r) - 1)]
  let u := s ^ (2 ^ r)
  let z := ∏ i ∈ Finset.range r, s ^ (2 ^ i) / (s ^ (2 ^ i) + 1)
  let x := 1 - 1 / s
  have eqn : z * (1 - 1 / u) = x := reference_euler_product s hs r
  have hu0 : u ≠ 0 := ne_of_gt (lt_trans zero_lt_one hu)
  have eqn' : z * (u - 1) = x * u := by
    calc
      z * (u - 1) = (z * (1 - 1 / u)) * u := by field_simp [hu0] <;> ring
      _ = x * u := by rw [eqn]
  change z - x = x / (u - 1)
  apply (eq_div_iff (sub_ne_zero.mpr (ne_of_gt hu))).2
  linear_combination eqn'

/-- For every positive integer numerator, the sorted integer reference factors attain the bound. -/
theorem integer_reference_gap (a r : ℕ) (ha : 0 < a) :
    (∏ i ∈ Finset.range r,
      let p : ℕ := (a + 1) ^ (2 ^ i) + 1
      ((p : ℝ) - 1) / p) - (a : ℝ) / ((a : ℝ) + 1) =
      ((a : ℝ) / ((a : ℝ) + 1)) / ((((a + 1) ^ (2 ^ r) : ℕ) : ℝ) - 1) := by
  have hpos : 0 < (a : ℝ) := by exact_mod_cast ha
  have hx : 1 - 1 / ((a : ℝ) + 1) = (a : ℝ) / ((a : ℝ) + 1) := by
    have hne : (a : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne] <;> ring
  simpa [hx] using reference_gap ((a : ℝ) + 1) (by linarith) r

end MathFleet.W28.SharpEulerReference
