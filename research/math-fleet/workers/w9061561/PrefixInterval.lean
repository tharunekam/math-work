import Mathlib

namespace W9061561.PrefixInterval

def evenTriangle (b : ℕ) : ℕ := 2 * b ^ 2 + b

private theorem crosses (x m p W : ℕ)
    (hW : 32 * (p + 1) * (m + 1) ^ 2 ≤ W) (hx : evenTriangle x < p * W) :
    evenTriangle (x + m) < (p + 1) * W := by
  have hm : 32 * m ^ 2 * p < W := by
    nlinarith only [hW, Nat.zero_le m, Nat.zero_le p, Nat.zero_le (m * p), Nat.zero_le (m ^ 2)]
  have hwpos : 0 < W := by omega
  have small : 2 * x ^ 2 ≤ p * W := by dsimp [evenTriangle] at hx; omega
  have sq : (8 * m * x) ^ 2 < W ^ 2 := by
    calc
      (8 * m * x) ^ 2 = (32 * m ^ 2) * (2 * x ^ 2) := by ring
      _ ≤ (32 * m ^ 2) * (p * W) := Nat.mul_le_mul_left _ small
      _ = (32 * m ^ 2 * p) * W := by ring
      _ < W * W := Nat.mul_lt_mul_of_pos_right hm hwpos
      _ = W ^ 2 := by ring
  have lead : 8 * m * x < W := by
    by_contra! h
    have opp := Nat.mul_le_mul h h
    rw [pow_two, pow_two] at sq
    omega
  have rest : 4 * m ^ 2 + 2 * m < W := by
    nlinarith only [hW, Nat.zero_le m, Nat.zero_le p, Nat.zero_le (m * p),
      Nat.zero_le (m ^ 2), Nat.zero_le (p * m ^ 2)]
  have step : 4 * m * x + 2 * m ^ 2 + m < W := by omega
  have ex : evenTriangle (x + m) = evenTriangle x + (4 * m * x + 2 * m ^ 2 + m) := by
    unfold evenTriangle
    ring
  rw [ex]
  nlinarith only [hx, step]

/-- Every prescribed sufficiently long decimal-prefix interval contains an even-index
triangle on an arbitrary half-index congruence class. The bound is effective. -/
theorem interval_in_class (r m p W : ℕ) (hm : 0 < m) (hr : r < m)
    (hW : 32 * (p + 1) * (m + 1) ^ 2 ≤ W) :
    ∃ t : ℕ, p * W ≤ evenTriangle (r + m * t) ∧
      evenTriangle (r + m * t) < (p + 1) * W := by
  have start : evenTriangle r < W := by
    have rr := Nat.mul_le_mul hr.le hr.le
    dsimp [evenTriangle]
    nlinarith only [rr, hr, hW, Nat.zero_le m, Nat.zero_le p,
      Nat.zero_le (m * p), Nat.zero_le (m ^ 2), Nat.zero_le (p * m ^ 2)]
  have goes : ∃ t : ℕ, p * W ≤ evenTriangle (r + m * t) := by
    refine ⟨p * W, ?_⟩
    have gu : 1 * (p * W) ≤ m * (p * W) := Nat.mul_le_mul_right (p * W) hm
    dsimp [evenTriangle]
    omega
  refine ⟨Nat.find goes, Nat.find_spec goes, ?_⟩
  cases he : Nat.find goes with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero]
    nlinarith only [start, Nat.zero_le (p * W)]
  | succ j =>
    have hj : j < Nat.find goes := by omega
    have small : evenTriangle (r + m * j) < p * W :=
      Nat.lt_of_not_ge (Nat.find_min goes hj)
    have g := crosses (r + m * j) m p W hW small
    simpa only [Nat.mul_succ, Nat.add_assoc] using g

end W9061561.PrefixInterval
