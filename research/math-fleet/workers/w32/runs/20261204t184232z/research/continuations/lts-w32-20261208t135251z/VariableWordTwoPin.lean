import Mathlib

namespace Fleet661

-- Elementary arithmetic interfaces for the research-only two-pin proof.
theorem variable_word_two_pin_subtraction (a b c d e f : ℝ)
    (h₁ : a - b = c + d) (h₂ : a - b = e + f) :
    (c - e) + (d - f) = 0 := by
  linarith

theorem variable_word_two_pin_cancel (W P E L Z V V' : ℝ)
    (hE : 0 < E) (hL : 0 ≤ L)
    (h₁ : W^2 * E ≤ L * Z)
    (h₂ : Z ≤ 2 * (P * E) * (V + V')) :
    W^2 ≤ 2 * P * L * (V + V') := by
  have h : W^2 * E ≤ (2 * P * L * (V + V')) * E := by
    calc
      W^2 * E ≤ L * Z := h₁
      _ ≤ L * (2 * (P * E) * (V + V')) := mul_le_mul_of_nonneg_left h₂ hL
      _ = (2 * P * L * (V + V')) * E := by ring
  by_contra! hn
  exact (not_lt_of_ge h) (mul_lt_mul_of_pos_right hn hE)

theorem variable_word_two_pin_uniform (W P L V V' T : ℝ)
    (hP : 0 ≤ P) (hL : 0 ≤ L) (hV : V ≤ T) (hV' : V' ≤ T)
    (h : W^2 ≤ 2 * P * L * (V + V')) :
    W^2 ≤ 4 * P * L * T := by
  have hPL : 0 ≤ 2 * P * L := by positivity
  calc
    W^2 ≤ 2 * P * L * (V + V') := h
    _ ≤ 2 * P * L * (T + T) :=
      mul_le_mul_of_nonneg_left (add_le_add hV hV') hPL
    _ = 4 * P * L * T := by ring

theorem variable_word_two_pin_energy (m n K C e : ℝ)
    (hK : 0 ≤ K)
    (henergy : m*n^2 ≤ K*(m*n+2*C))
    (hinc : 2*C ≤ n*(n-1)+2*(m-1)*e) :
    m*n^2 ≤ K*(m*n+n*(n-1)+2*(m-1)*e) := by
  exact henergy.trans (mul_le_mul_of_nonneg_left
    (by linarith) hK)

end Fleet661
