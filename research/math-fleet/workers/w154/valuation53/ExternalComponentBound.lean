import Mathlib

/-! The abundance and cyclotomic estimates for a free component of even
support give a lower bound for every external odd component. The first
lemma clears all denominators. The last restores strictness by parity. -/

namespace ExternalComponentBound

/-- A multiplicative abundance gap gives a polynomial lower bound for C. -/
theorem polynomial_bound {X C W H : ℚ} (hx : 2 ≤ X) (hc : 0 < C)
    (hw : 0 < W) (balance : W * H = 2) (outside : W * (1 + 1/C) < 2)
    (envelope : H * (X^3-X-1) ≤ (X+1) * (X^2-1)) :
    X^3-X-1 < C * X^2 := by
  have square : 0 ≤ X^2-2 := by nlinarith [sq_nonneg (X-2)]
  have positive : 0 < X^3-X-1 := by
    nlinarith [mul_nonneg (show 0 ≤ X by linarith) square]
  rw [← balance] at outside
  have gap : 1 + 1/C < H := (mul_lt_mul_left hw).mp outside
  have first := lt_of_lt_of_le (mul_lt_mul_of_pos_right gap positive) envelope
  have scaled := mul_lt_mul_of_pos_left first hc
  have cancel : C * (1 + 1/C) = C+1 := by
    calc
      C * (1 + 1/C) = C + C/C := by ring
      _ = C+1 := by rw [div_self (ne_of_gt hc)]
  rw [← mul_assoc, cancel] at scaled
  nlinarith only [scaled]

/-- Integrality locates an external component above the preceding integer. -/
theorem integer_cutoff {x c : ℕ} (hx : 2 ≤ x)
    (gap : (x : ℚ)^3-x-1 < (c : ℚ) * (x : ℚ)^2) : x ≤ c := by
  by_contra! bad
  have inc : c+1 ≤ x := by omega
  have incQ : (c : ℚ)+1 ≤ (x : ℚ) := by exact_mod_cast inc
  have hxQ : (2 : ℚ) ≤ x := by exact_mod_cast hx
  have cap := mul_le_mul_of_nonneg_right
    (show (c : ℚ) ≤ (x : ℚ)-1 by linarith) (sq_nonneg (x : ℚ))
  nlinarith [sq_nonneg ((x : ℚ)-2)]

/-- Every external odd prime power exceeds the even cutoff X, given the
component's exact balance, remaining abundance and cyclotomic envelope. -/
theorem external_component {x c : ℕ} {W H : ℚ} (hx : 2 ≤ x) (hc : 0 < c)
    (evenX : x % 2 = 0) (oddC : c % 2 = 1) (hw : 0 < W)
    (balance : W * H = 2) (outside : W * (1 + 1/(c : ℚ)) < 2)
    (envelope : H * ((x : ℚ)^3-x-1) ≤ ((x : ℚ)+1) * ((x : ℚ)^2-1)) :
    x < c := by
  have bound := polynomial_bound (by exact_mod_cast hx : (2 : ℚ) ≤ x)
    (by exact_mod_cast hc : (0 : ℚ) < c) hw balance outside envelope
  have cutoff := integer_cutoff hx bound
  omega

end ExternalComponentBound
