import Mathlib

/-! A finite obstruction to exact doubling for integer-valued extremal functions. -/

namespace W65.DyadicDrop

/-- A single positive integral excess cannot survive every doubling through the scale
`2 ^ J ≥ 4 * q` under the square-point Lindström upper estimate. Only the terminal upper
estimate is required. -/
theorem exists_drop (H : ℕ → ℕ) {q J : ℕ} (hq : 2 ≤ q)
    (initial : q + 1 ≤ H q) (scale : 4 * q ≤ 2 ^ J)
    (terminal : (H (2 ^ J * q) : ℝ) ≤ (2 ^ J * q : ℕ) + Real.sqrt (2 ^ J * q : ℕ) + 1) :
    ∃ j < J, H (2 ^ (j + 1) * q) < 2 * H (2 ^ j * q) := by
  by_contra! no_drop
  have grows : ∀ j ≤ J, 2 ^ j * (q + 1) ≤ H (2 ^ j * q) := by
    intro j
    induction j with
    | zero =>
      intro _
      simpa using initial
    | succ j ih =>
      intro hj
      have prev := ih (by omega)
      have step := no_drop j (by omega)
      calc
        2 ^ (j + 1) * (q + 1) = 2 * (2 ^ j * (q + 1)) := by ring
        _ ≤ 2 * H (2 ^ j * q) := Nat.mul_le_mul_left 2 prev
        _ ≤ H (2 ^ (j + 1) * q) := step
  let t : ℕ := 2 ^ J
  have large : 4 * q ≤ t := scale
  have tlarge : 8 ≤ t := by omega
  have base : (t : ℝ) * ((q : ℝ) + 1) ≤ (H (t * q) : ℝ) := by
    exact_mod_cast grows J le_rfl
  have ub : (H (t * q) : ℝ) ≤ (t : ℝ) * q + Real.sqrt ((t : ℝ) * q) + 1 := by
    simpa only [Nat.cast_mul] using terminal
  have scale' : (4 : ℝ) * q ≤ (t : ℝ) := by exact_mod_cast large
  have eight : (8 : ℝ) ≤ (t : ℝ) := by exact_mod_cast tlarge
  have sqbound : (t : ℝ) * q ≤ ((t : ℝ) / 2) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ (t : ℝ) by positivity) (sub_nonneg.mpr scale')]
  have rootbound : Real.sqrt ((t : ℝ) * q) ≤ (t : ℝ) / 2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, sqbound⟩
  linarith

#print axioms exists_drop

end W65.DyadicDrop
