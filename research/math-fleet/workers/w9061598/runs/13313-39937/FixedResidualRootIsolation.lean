import Std

/-! Integer root isolation for smooth-successor tests in the fixed-rank
Erdős 1052 branch. All variables are ordinary natural numbers. -/

namespace E1052ResidualSuccessors

private theorem step_gap (r a t : Nat) (hr : 1 < r) :
    (r - 1) ^ (a + t + 1) + r ^ a ≤ r ^ (a + t + 1) := by
  have monotone := Nat.pow_le_pow_left (Nat.sub_le r 1) (a + t)
  have lower : r ^ a ≤ r ^ (a + t) :=
    Nat.pow_le_pow_right (by omega) (by omega : a ≤ a + t)
  calc
    (r - 1) ^ (a + t + 1) + r ^ a =
        (r - 1) ^ (a + t) * (r - 1) + r ^ a := by rw [Nat.pow_succ]
    _ ≤ r ^ (a + t) * (r - 1) + r ^ (a + t) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ monotone) lower
    _ = r ^ (a + t + 1) := by
      rw [← Nat.mul_succ, Nat.sub_add_cancel (by omega : 1 ≤ r), Nat.pow_succ]

/-- Subtracting a lower power puts the integer between two consecutive scaled powers. -/
theorem scaled_bracket (r h a b : Nat) (hr : 1 < r) (hh : 0 < h) (hb : 0 < b) :
    (2 * h) * (r - 1) ^ (a + b) ≤ (2 * h) * r ^ (a + b) - r ^ a ∧
    (2 * h) * r ^ (a + b) - r ^ a < (2 * h) * r ^ (a + b) := by
  cases b with
  | zero => omega
  | succ t =>
    have hgap := Nat.mul_le_mul_left (2 * h) (step_gap r a t hr)
    rw [Nat.mul_add] at hgap
    have scaled : r ^ a ≤ (2 * h) * r ^ a := by
      calc r ^ a = 1 * r ^ a := (Nat.one_mul _).symm
           _ ≤ (2 * h) * r ^ a := Nat.mul_le_mul_right _ (by omega)
    have hp := Nat.pow_pos (by omega : 0 < r) a
    have hp' := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hh)
      (Nat.pow_pos (by omega : 0 < r) (a + t + 1))
    change (2 * h) * (r - 1) ^ (a + t + 1) ≤ (2 * h) * r ^ (a + t + 1) - r ^ a ∧
      (2 * h) * r ^ (a + t + 1) - r ^ a < (2 * h) * r ^ (a + t + 1)
    omega

/-- Any candidate satisfying the original Diophantine equation is the
successor of its exact integer-root index. -/
theorem unique_root (r h a b c g : Nat) (hr : 1 < r) (hh : 0 < h) (hb : 0 < b)
    (hc : c = (2 * h) * r ^ (a + b) - r ^ a)
    (hg₁ : (2 * h) * g ^ (a + b) ≤ c)
    (hg₂ : c < (2 * h) * (g + 1) ^ (a + b)) : r = g + 1 := by
  obtain ⟨lo, hi⟩ := scaled_bracket r h a b hr hh hb
  rw [← hc] at lo hi
  by_cases hle : r ≤ g
  · have bound := Nat.mul_le_mul_left (2 * h) (Nat.pow_le_pow_left hle (a + b))
    omega
  · by_cases he : g + 1 ≤ r - 1
    · have bound := Nat.mul_le_mul_left (2 * h) (Nat.pow_le_pow_left he (a + b))
      omega
    · omega

end E1052ResidualSuccessors
